use super::*;

impl Emitter<'_> {
    pub(super) fn check_native_copy(
        &mut self,
        operation: SystemArrayCall,
        arguments: &[Value],
    ) -> Result<()> {
        let (source_start, destination, destination_start, count) = match operation {
            SystemArrayCall::Copy => (
                self.literal(ScalarKind::UdonInt, "0".into()),
                arguments[1],
                self.literal(ScalarKind::UdonInt, "0".into()),
                arguments[2],
            ),
            SystemArrayCall::CopyRange => (
                arguments[1].plain()?,
                arguments[2],
                arguments[3].plain()?,
                arguments[4],
            ),
            _ => unreachable!(),
        };
        let count = count.plain()?;
        let zero = self.literal(ScalarKind::UdonInt, "0".into());
        self.copy_requirement(
            BinaryOperator::GreaterEqualThan,
            count,
            zero,
            "ArgumentOutOfRangeException",
            "length",
        )?;
        self.copy_requirement(
            BinaryOperator::GreaterEqualThan,
            source_start,
            zero,
            "ArgumentOutOfRangeException",
            "sourceIndex",
        )?;
        let source_length = self.copy_length(arguments[0])?;
        // Rejecting negative counts first keeps length - count within Int32.
        let remaining = self.scalar_binary(BinaryOperator::Subtraction, source_length, count)?;
        self.copy_requirement(
            BinaryOperator::LessEqualThan,
            source_start,
            remaining,
            "ArgumentException",
            "sourceArray",
        )?;
        self.copy_requirement(
            BinaryOperator::GreaterEqualThan,
            destination_start,
            zero,
            "ArgumentOutOfRangeException",
            "destinationIndex",
        )?;
        let destination_length = self.copy_length(destination)?;
        let remaining =
            self.scalar_binary(BinaryOperator::Subtraction, destination_length, count)?;
        self.copy_requirement(
            BinaryOperator::LessEqualThan,
            destination_start,
            remaining,
            "ArgumentException",
            "destinationArray",
        )
    }
    fn copy_length(&mut self, value: Value) -> Result<ScalarValue> {
        let length = match value.ty.payload {
            Some(PayloadKind::TypedArray(_)) => self.typed_array_length_int32(value)?,
            Some(PayloadKind::NativeArray(_)) => self.native_array_length_int32(value)?,
            _ => unreachable!(),
        };
        Ok(ScalarValue {
            slot: length.0,
            kind: ScalarKind::UdonInt,
        })
    }
    fn copy_requirement(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
        name: &str,
        parameter: &str,
    ) -> Result<()> {
        let valid = self.scalar_binary(operator, left, right)?;
        let invalid = self.out_of_range_label();
        let done = self.label();
        self.push(valid.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&invalid);
        let message = self.literal(ScalarKind::String, parameter.into());
        let error = self.language_error(name, message);
        self.capture_exception(error)?;
        self.raise()?;
        self.mark(&done);
        Ok(())
    }
}
