use super::integer::Int32Value;
use super::*;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    /// `cell += operand` that stops at `i32::MAX`. Both are non-negative, so the wrapped sum is
    /// negative exactly when the exact sum left Int32.
    pub(super) fn int32_saturating_add(&mut self, cell: SlotId, operand: Int32Value) -> Result<()> {
        self.abi_extern(KnownExtern::IntAdd.signature(), &[cell, operand.0], cell);
        let zero = self.int32_constant(0);
        let int = |slot| ScalarValue {
            slot,
            kind: ScalarKind::UdonInt,
        };
        let wrapped = self.udon_int_binary(BinaryOperator::LessThan, int(cell), int(zero.0))?;
        let keep = self.label();
        self.push(wrapped.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(keep));
        let cap = self.int32_constant(i32::MAX);
        self.copy(cap.0, cell);
        self.mark(&keep);
        Ok(())
    }
}
