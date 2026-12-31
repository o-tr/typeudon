use super::*;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    fn typeof_refusal() -> anyhow::Error {
        crate::refusals::reject(
            crate::refusals::RuleId::TypeofCurrentlyRequiresAnOrdinaryPrimitiveOr,
            format_args!("typeof currently requires an ordinary primitive or nullish value"),
        )
    }

    pub(super) fn scalar_truthiness(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        // Truthiness observes the number-backed value; it does not admit
        // arithmetic between the narrower native carriers.
        let value = self.widen_number_backed(value);
        if value.kind == ScalarKind::Boolean {
            return Ok(value);
        }
        let empty = self.temporary(value.kind);
        let (signature, kind) =
            binary_signature(BinaryOperator::StrictInequality, value.kind, value.kind)?;
        let nonempty = self.extern_value(&signature, &[value, empty], kind);
        if matches!(
            value.kind,
            ScalarKind::String
                | ScalarKind::UdonInt
                | ScalarKind::UdonUInt
                | ScalarKind::UdonULong
                | ScalarKind::UdonLong
                | ScalarKind::BigInt
        ) {
            return Ok(nonempty);
        }
        // IEEE NaN compares unequal to zero, so also require self-equality.
        let end = self.label();
        self.push(nonempty.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let (signature, kind) =
            binary_signature(BinaryOperator::StrictEquality, value.kind, value.kind)?;
        let not_nan = self.extern_value(&signature, &[value, value], kind);
        self.copy(not_nan.slot, nonempty.slot);
        self.mark(&end);
        Ok(nonempty)
    }

    pub(super) fn typeof_value(&mut self, value: Value) -> Result<ScalarValue> {
        if let Some(absence) = value.fixed_absence() {
            return Ok(self.string_literal(if absence.null { "object" } else { "undefined" }));
        }
        if Self::is_mixed(value.ty)
            && let Some(known) = self.known_box(value)
        {
            // The kind a declaration fixed is a text the program knows, which tests of it fold.
            let spelling = match known.kind {
                ScalarKind::Number => "number",
                ScalarKind::String => "string",
                ScalarKind::Boolean => "boolean",
                ScalarKind::BigInt => "bigint",
                _ => bail!("typeof of a union of primitive kinds"),
            };
            return Ok(self.string_literal(spelling));
        }
        let present = match value.ty.payload {
            Some(PayloadKind::Scalar(kind)) => Some(kind.typeof_spelling()),
            Some(payload) if self.is_function_payload(payload) => Some(JsKind::Function.spelling()),
            Some(payload @ PayloadKind::Object(_)) => match self.runtime_js_kind(payload) {
                JsKind::Object => Some(JsKind::Object.spelling()),
                _ => return Err(Self::typeof_refusal()),
            },
            Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable | PayloadKind::Mixed(_))
            | None => None,
            Some(_) => return Err(Self::typeof_refusal()),
        };
        if let Some(spelling) = present
            && value.plain_scalar().is_some()
        {
            // The operand has already been evaluated. The present scalar representation fixes
            // typeof, independently of the authored type and of whether extern folding is on.
            return Ok(self.string_literal(spelling));
        }
        let result = self.temporary(ScalarKind::String);
        let done = self.label();
        let tag = self.tag(value);
        for (possible, discriminator, spelling) in [
            (value.ty.null, 1, "object"),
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
        if let Some(spelling) = present {
            let text = self.literal(ScalarKind::String, spelling.into());
            self.copy(text.slot, result.slot);
        } else if Self::is_mixed(value.ty) {
            self.mixed_typeof(value, result)?;
        }
        if value.ty.is_opaque() {
            // Why the kinds are tested one by one and not looked up: five of them, in a program
            // that asks about one or two.
            let actual = self.opaque_kind(value);
            for kind in JsKind::ALL {
                if kind == JsKind::Function && self.objects.function_views.is_empty() {
                    continue;
                }
                let wanted = self.int32_literal(i32::from(kind as u8));
                let matched = self.tags_equal(actual, wanted.0);
                let next = self.label();
                self.push(matched.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(next));
                let text = self.literal(ScalarKind::String, kind.spelling().into());
                self.copy(text.slot, result.slot);
                self.buffer.code.push(Instruction::Jump(done));
                self.mark(&next);
            }
            self.halt();
        }
        self.mark(&done);
        Ok(result)
    }

    /// A number reaches `Debug.Log` as the raw double and is not turned into JavaScript's `String(x)`
    /// first: `Debug` is a Unity API whose Node stub prints nothing, so its text is defined by Unity's
    /// `double.ToString()` (rules and sources in `src/stubs/NumberFormat.ts`), and the Node-notation `console.*` takes only
    /// strings.
    pub(super) fn log_value(&mut self, value: Value, level: LogLevel) -> Result<()> {
        if value.ty == ValueType::native(NativeKind::Vector3) {
            self.log_slot(value.slot(), level);
            return Ok(());
        }
        numeric_contract::require_debug_log_operand(value.ty)?;
        if value.ty.payload.is_none() {
            let null = self.null_object();
            self.log_slot(null, level);
        } else if value.ty.nullable() {
            let absent = self.label();
            let end = self.label();
            let zero = self.tag_literal(0);
            let present = self.tags_equal(value.tag_slot(), zero);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(absent));
            self.log_present(value.present(), level)?;
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&absent);
            let null = self.null_object();
            self.log_slot(null, level);
            self.mark(&end);
        } else {
            self.log_present(value, level)?;
        }
        Ok(())
    }

    /// Logs a present scalar, or a present union as the kind it holds.
    fn log_present(&mut self, value: Value, level: LogLevel) -> Result<()> {
        if Self::is_mixed(value.ty) {
            return self.mixed_dispatch(value, |emitter, scalar| {
                emitter.log_slot(scalar.plain()?.slot, level);
                Ok(())
            });
        }
        self.log_slot(value.plain()?.slot, level);
        Ok(())
    }

    fn log_slot(&mut self, slot: SlotId, level: LogLevel) {
        let name = match level {
            LogLevel::Log => KnownExtern::DebugLog.signature(),
            LogLevel::Warning => KnownExtern::DebugLogWarning.signature(),
            LogLevel::Error => KnownExtern::DebugLogError.signature(),
        };
        self.push(slot);
        self.buffer.code.push(Instruction::Extern(name.into(), 1));
    }

    /// `console.*` writes one line of the text Node prints for its primitive arguments, separated
    /// by one space. The single string case keeps the direct log; every other case converts each
    /// argument before joining.
    pub(super) fn log_console(
        &mut self,
        arguments: &[Value],
        argument_exprs: &[Expr],
        level: LogLevel,
    ) -> Result<Option<Value>> {
        if arguments.is_empty() {
            let text = self.literal(ScalarKind::String, String::new());
            self.log_slot(text.slot, level);
            return Ok(None);
        }
        if arguments.len() == 1 && arguments[0].ty == ValueType::plain(ScalarKind::String) {
            self.log_slot(arguments[0].slot(), level);
            return Ok(None);
        }
        if arguments.len() > 1 && !self.console_join_is_literal(arguments[0]) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TextConversionRequiresAPrimitiveValueOr,
                format_args!(
                    "console logging with multiple arguments requires a known first string without format directives; pass one template string"
                ),
            ));
        }
        let mut text: Option<ScalarValue> = None;
        for (index, value) in arguments.iter().copied().enumerate() {
            let never_negative_zero = argument_exprs
                .get(index)
                .is_some_and(|expr| self.never_negative_zero(expr));
            let part = self.with_dynamic_printer(|emitter| {
                emitter.console_to_text(value, never_negative_zero)
            })?;
            text = Some(match text {
                None => part,
                Some(previous) => {
                    let space = self.literal(ScalarKind::String, " ".to_owned());
                    let joined = self.concat(previous, space)?;
                    self.concat(joined, part)?
                }
            });
        }
        let text = text.expect("non-empty console arguments produce text");
        self.log_slot(text.slot, level);
        Ok(None)
    }

    // With a following argument Node interprets a first string as a format. Even
    // `%%` changes the text. Unknown directives and a trailing percent stay literal.
    fn console_join_is_literal(&self, first: Value) -> bool {
        if first.ty.payload != Some(PayloadKind::Scalar(ScalarKind::String))
            && !numeric::may_be_string_union(first.ty)
        {
            return true;
        }
        self.slots
            .known_strings
            .get(&first.slot())
            .is_some_and(|units| {
                !units.windows(2).any(|pair| {
                    pair[0] == u16::from(b'%')
                        && b"%sdifjOoc".iter().any(|&code| pair[1] == u16::from(code))
                })
            })
    }

    fn require_console_log_operand(ty: ValueType) -> Result<()> {
        let supported = ty.payload.is_none()
            || match ty.payload {
                Some(PayloadKind::Scalar(kind)) => matches!(
                    kind,
                    ScalarKind::String
                        | ScalarKind::Number
                        | ScalarKind::Boolean
                        | ScalarKind::Single
                        | ScalarKind::UdonByte
                ),
                Some(PayloadKind::Mixed(kinds)) => kinds.kinds().all(|kind| {
                    matches!(
                        kind,
                        ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean
                    )
                }),
                _ => false,
            };
        if supported {
            Ok(())
        } else {
            Err(crate::refusals::reject(
                crate::refusals::RuleId::TextConversionRequiresAPrimitiveValueOr,
                format_args!(
                    "console logging requires a string, number, boolean, null or undefined value; pass one template string"
                ),
            ))
        }
    }

    fn console_to_text(&mut self, value: Value, never_negative_zero: bool) -> Result<ScalarValue> {
        Self::require_console_log_operand(value.ty)?;
        if !value.ty.nullable() {
            if Self::is_mixed(value.ty) {
                return self.console_mixed_text(value, never_negative_zero);
            }
            return self.console_scalar_to_text(value.plain()?, never_negative_zero);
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
        if value.ty.payload.is_some() {
            let present = value.present();
            let text = if Self::is_mixed(present.ty) {
                self.console_mixed_text(present, never_negative_zero)?
            } else {
                self.console_scalar_to_text(present.plain()?, never_negative_zero)?
            };
            self.copy(text.slot, result.slot);
        }
        self.mark(&done);
        Ok(result)
    }

    fn console_mixed_text(
        &mut self,
        value: Value,
        never_negative_zero: bool,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::String);
        self.mixed_dispatch(value, |emitter, scalar| {
            let plain = scalar.plain()?;
            let text = emitter.console_scalar_to_text(plain, never_negative_zero)?;
            emitter.copy(text.slot, result.slot);
            Ok(())
        })?;
        Ok(result)
    }

    fn console_scalar_to_text(
        &mut self,
        value: ScalarValue,
        never_negative_zero: bool,
    ) -> Result<ScalarValue> {
        if value.kind.is_number_backed() {
            let widened = self.widen_number_backed(value);
            if never_negative_zero {
                self.scalar_to_text(widened)
            } else {
                self.console_number_text(widened)
            }
        } else {
            self.scalar_to_text(value)
        }
    }

    /// Node's console prints negative zero as `-0`, unlike `String(-0)`.
    fn console_number_text(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        if let Some(bits) = self.proof.known_numbers.get(&value.slot).copied() {
            if bits == (-0f64).to_bits() {
                return Ok(self.literal(ScalarKind::String, "-0".to_owned()));
            }
            return self.scalar_to_text(value);
        }
        let regular = self.scalar_to_text(value)?;
        let result = self.temporary(ScalarKind::String);
        self.copy(regular.slot, result.slot);
        let done = self.label();
        let zero = self.literal(ScalarKind::Number, format!("{:016x}", 0f64.to_bits()));
        let is_zero = self.scalar_binary(BinaryOperator::StrictEquality, value, zero)?;
        self.push(is_zero.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let one = self.literal(ScalarKind::Number, format!("{:016x}", 1f64.to_bits()));
        let reciprocal = self.scalar_binary(BinaryOperator::Division, one, value)?;
        let negative = self.scalar_binary(BinaryOperator::LessThan, reciprocal, zero)?;
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let negative_zero = self.literal(ScalarKind::String, "-0".to_owned());
        self.copy(negative_zero.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
}
