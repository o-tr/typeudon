use super::*;
use crate::fold::Const;
use crate::hir::ConvertCall;
use typeudon_externs::KnownExtern;
use typeudon_externs::fault_contracts::IntegerGuard;

impl Emitter<'_> {
    pub(super) fn udon_float_call(&mut self, value: Value) -> Result<ScalarValue> {
        let value = value.plain()?;
        if value.kind == ScalarKind::Number
            && let Some(bits) = self.proof.known_numbers.get(&value.slot).copied()
        {
            let narrowed = typeudon_hir::constant::udon_float(f64::from_bits(bits));
            return Ok(self.single_literal(narrowed));
        }
        let value = self.widen_single(value);
        let result = self.temporary(ScalarKind::Single);
        let zero = self.literal(ScalarKind::Single, ScalarKind::Single.default_initializer());
        self.copy(zero.slot, result.slot);
        let end = self.label();
        let finite = self.is_finite_number(value)?;
        self.push(finite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.abi_extern(
            KnownExtern::ConvertToSingle.signature(),
            &[value.slot],
            result.slot,
        );
        self.mark(&end);
        Ok(result)
    }
    /// `--why`: `Convert.ToInt32` of a Number is one runtime call that rounds to even and throws
    /// outside Int32. A range inside Int32 is not reported, as the operand is then a whole number
    /// the call leaves alone; any other operand is.
    pub(super) fn why_convert_int32(
        &self,
        contract: ConvertCall,
        origin: Origin,
        argument: Value,
        range: Option<integer_range::Range>,
    ) {
        if !self.diagnostics.missed.enabled()
            || origin.end <= origin.start
            || contract.output != ScalarKind::UdonInt
            || contract.input != ScalarKind::Number
            || argument.ty != ValueType::plain(ScalarKind::Number)
            || argument
                .plain()
                .is_ok_and(|number| self.int32_source(number).is_some())
        {
            return;
        }
        let reason = match range.filter(|range| range.matches_type(argument.ty)) {
            Some(range) if range.fits_int32() => {
                return;
            }
            Some(range) => format!("its range [{}, {}] leaves Int32", range.min, range.max),
            None => "no integer range is known for it".to_owned(),
        };
        self.diagnostics.missed.record(
            "int32-conversion",
            origin,
            format!(
                "the argument of `Convert.ToInt32` is converted by a runtime call that rounds and throws outside Int32: {reason}"
            ),
            None,
        );
    }
    /// Prepare the actual scalar for the checker-selected ABI parameter without
    /// selecting another overload. The same physical kind needs no conversion;
    /// a Single widens exactly to the selected Number carrier.
    pub(super) fn prepare_selected_scalar_argument(
        &mut self,
        actual: ScalarValue,
        selected: ScalarKind,
    ) -> Result<Option<ScalarValue>> {
        use super::store_fit::SelectedScalarFit;
        match super::store_fit::selected_scalar_fit(actual.kind, selected) {
            SelectedScalarFit::Exact => Ok(Some(actual)),
            SelectedScalarFit::WidenSingle => Ok(Some(self.widen_single(actual))),
            SelectedScalarFit::NumberForSingle => Err(super::nullable::number_for_single_error()),
            SelectedScalarFit::Mismatch => Ok(None),
        }
    }

    /// Compare in the source carrier. Converting to Number first would lose
    /// the distinction between Int64::MAX and its unsigned successor.
    fn guard_integer_conversion(&mut self, input: ScalarValue, guard: IntegerGuard) -> Result<()> {
        let overflow = self.out_of_range_label();
        let valid = self.label();
        let max = match guard {
            IntegerGuard::Signed { min, max } => {
                let low = self.wide_literal(input.kind, Const::I64(min));
                let above_min = self.scalar_binary(BinaryOperator::GreaterEqualThan, input, low)?;
                self.push(above_min.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(overflow));
                Const::I64(max)
            }
            IntegerGuard::Unsigned { max } => Const::U64(max),
        };
        let high = self.wide_literal(input.kind, max);
        let exceeds = self.scalar_binary(BinaryOperator::GreaterThan, input, high)?;
        self.push(exceeds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(valid));
        self.mark(&overflow);
        let message = self.literal(ScalarKind::String, String::new());
        let error = self.language_error("OverflowException", message);
        self.capture_exception(error)?;
        self.raise()?;
        self.mark(&valid);
        Ok(())
    }

    pub(super) fn convert_call(
        &mut self,
        contract: ConvertCall,
        actual: Value,
        arguments: &[Expr],
    ) -> Result<ScalarValue> {
        let actual = actual.plain()?;
        // Overload selection belongs to the authenticated signature. Marshaling
        // cannot select a different overload based on an erased assertion.
        let input = if super::store_fit::number_for_single(
            ValueType::plain(actual.kind),
            ValueType::plain(contract.input),
        ) {
            // Convert is itself an explicit conversion operation, unlike an
            // ordinary ABI argument. Keep its existing Double-to-Single path.
            let narrowed = self.temporary(ScalarKind::Single);
            self.abi_extern(
                KnownExtern::ConvertToSingle.signature(),
                &[actual.slot],
                narrowed.slot,
            );
            narrowed
        } else if let Some(input) = self.prepare_selected_scalar_argument(actual, contract.input)? {
            input
        } else {
            bail!("actual Convert argument cannot be marshaled to its selected overload")
        };
        if let Some(guard) = analysis::exception_flow::integer_conversion_guard(contract, arguments)
        {
            self.guard_integer_conversion(input, guard)?;
        }
        let method = match contract.output {
            ScalarKind::UdonInt => "ToInt32",
            ScalarKind::UdonLong => "ToInt64",
            ScalarKind::UdonUInt => "ToUInt32",
            ScalarKind::UdonULong => "ToUInt64",
            ScalarKind::Single => "ToSingle",
            ScalarKind::Number => "ToDouble",
            ScalarKind::Boolean => "ToBoolean",
            _ => unreachable!("unsupported Convert result capability"),
        };
        let result = self.temporary(contract.output);
        self.abi_extern(
            &typeudon_externs::signature(
                "SystemConvert",
                method,
                &[contract.input.udon_type()],
                contract.output.udon_type(),
            ),
            &[input.slot],
            result.slot,
        );
        Ok(result)
    }
}
