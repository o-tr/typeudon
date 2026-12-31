use super::*;
use crate::integer::Int32Value;
use typeudon_externs::KnownExtern;
use typeudon_hir::literals::{NegativeZero, int32_value};

/// Why a dense switch is not always a table: the table is filled once per run of the program and
/// every dispatch pays a bounds check, a lookup and an indirect jump, so it wins only once enough
/// tests would precede the taken case.
const MAX_SPAN: usize = 256;
const MIN_CASES: usize = 3;

/// The dense integer cases of a switch: `labels[case]` for each distinct value from `first`.
pub(super) struct SwitchTable {
    first: i32,
    /// The case index that a value in `first..first + targets.len()` jumps to, if any.
    targets: Vec<Option<usize>>,
}

/// The Int32 a case test names, of the kind the discriminant has. Why not accept either kind: strict
/// equality between a Number and an Int32 is a checked comparison that the table would skip.
fn case_value(test: &Expr, double: bool) -> Option<i32> {
    match &test.kind {
        ExprKind::Literal(Literal::Int32(value)) if !double => Some(*value),
        ExprKind::Literal(Literal::Number(number)) if double => {
            int32_value(*number, NegativeZero::Zero)
        }
        // A case written as arithmetic on literals, such as `-1`. `-0` is `0` as a case value.
        ExprKind::Unary { .. } | ExprKind::Binary { .. } if double => int32_value(
            typeudon_hir::constant::closed(test)?.number()?,
            NegativeZero::Zero,
        ),
        _ => None,
    }
}

/// What the table replaces: the average failed tests before a taken case (a case body is entered
/// from the test that matched it) against the guard, bounds checks and lookup. Jobs are taken to
/// name each case equally often.
fn table_beats_chain(cases: usize, offset: bool, double: bool) -> bool {
    let [value, other, index, flag, cells, address, number] = std::array::from_fn(SlotId);
    let counted = |code: &[Instruction]| {
        instruction::cost::sequence_cost(code)
            .expect("switch sequences hold only counted instructions")
    };
    let compare = if double {
        [
            Instruction::Push(number),
            Instruction::Push(number),
            Instruction::Push(flag),
            Instruction::Extern(KnownExtern::DoubleEq.signature().into(), 3),
            Instruction::Push(flag),
        ]
    } else {
        [
            Instruction::Push(value),
            Instruction::Push(other),
            Instruction::Push(flag),
            Instruction::Extern(KnownExtern::IntEq.signature().into(), 3),
            Instruction::Push(flag),
        ]
    };
    let test = counted(&compare) + counted(&[Instruction::JumpIfFalse(LabelId(0))]);
    let chain = test * cases.saturating_sub(1) as u32 / 2 + test;
    let mut lookup = vec![
        Instruction::Push(flag),
        Instruction::Push(index),
        Instruction::Push(other),
        Instruction::Push(flag),
        Instruction::Extern(KnownExtern::IntLess.signature().into(), 3),
        Instruction::Push(flag),
        Instruction::Push(index),
        Instruction::Push(other),
        Instruction::Push(flag),
        Instruction::Extern(KnownExtern::IntLess.signature().into(), 3),
        Instruction::Push(flag),
        Instruction::Push(cells),
        Instruction::Push(index),
        Instruction::Push(address),
        Instruction::Extern(KnownExtern::UIntArrayGet.signature().into(), 3),
        Instruction::JumpIndirect(address),
        Instruction::JumpIfFalse(LabelId(0)),
        Instruction::JumpIfFalse(LabelId(0)),
        Instruction::JumpIfFalse(LabelId(0)),
    ];
    if offset {
        lookup.splice(
            1..1,
            [
                Instruction::Push(value),
                Instruction::Push(other),
                Instruction::Push(index),
                Instruction::Extern(KnownExtern::IntSub.signature().into(), 3),
            ],
        );
    }
    let table = counted(&lookup);
    table < chain
}

impl Emitter<'_> {
    /// The dense table of a switch that can be dispatched through an address table, when the
    /// instruction count says the table is cheaper than the chain of tests.
    pub(super) fn plan_switch_table(
        &self,
        discriminant: &Expr,
        value: Option<Value>,
        cases: &[SwitchCase],
    ) -> Option<SwitchTable> {
        let value = value?.plain().ok()?;
        if self.sliced()
            || self.storage.readiness.is_some()
            || !self.optimize_number_inputs
            || self.proof.known_numbers.contains_key(&value.slot)
            || self.slot_constant(value.slot).is_some()
        {
            return None;
        }
        let double = match value.kind {
            ScalarKind::UdonInt => false,
            ScalarKind::Number if self.int32_exact(discriminant) => true,
            _ => return None,
        };
        let mut values = Vec::new();
        for (index, case) in cases.iter().enumerate() {
            if let Some(test) = &case.test {
                values.push((case_value(test, double)?, index));
            }
        }
        // The first case with a value is the one that matches it.
        let mut distinct: Vec<(i32, usize)> = Vec::new();
        for (number, index) in values {
            if !distinct.iter().any(|(seen, _)| *seen == number) {
                distinct.push((number, index));
            }
        }
        if distinct.len() < MIN_CASES {
            return None;
        }
        let first = distinct.iter().map(|(number, _)| *number).min()?;
        let last = distinct.iter().map(|(number, _)| *number).max()?;
        let span = usize::try_from(i64::from(last) - i64::from(first) + 1).ok()?;
        if span > MAX_SPAN || span > 2 * distinct.len() + 2 {
            return None;
        }
        if !table_beats_chain(distinct.len(), first != 0, double) {
            return None;
        }
        let mut targets = vec![None; span];
        for (number, index) in distinct {
            targets[(i64::from(number) - i64::from(first)) as usize] = Some(index);
        }
        Some(SwitchTable { first, targets })
    }

    /// Emits the jump to the case of `value`. Why the bodies are not entered through their tests:
    /// a case is reached only from the table, so no test is left to repeat.
    pub(super) fn emit_switch_dispatch(
        &mut self,
        table: &SwitchTable,
        value: Value,
        labels: &[LabelId],
        default: LabelId,
    ) -> Result<()> {
        let value = value.plain()?;
        let int32 = if value.kind == ScalarKind::UdonInt {
            Int32Value(value.slot)
        } else {
            self.bounded_int32(value)
        };
        let built = self.temporary(ScalarKind::Boolean).slot;
        let cells = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__switch_table_{}", cells.0),
            ty: "SystemUInt32Array".into(),
            initializer: None,
        });
        // A table survives the call that filled it, so a recursive call must not save and
        // restore it.
        self.slots.stack_scratch.extend([built, cells]);
        let size = i32::try_from(table.targets.len()).context("switch table too large")?;
        let build = self.label();
        let ready = self.label();
        self.push(built);
        self.buffer.code.push(Instruction::JumpIfFalse(build));
        self.buffer.code.push(Instruction::Jump(ready));
        self.mark(&build);
        let length = self.int32_literal(size).0;
        self.abi_extern(KnownExtern::UIntArrayNew.signature(), &[length], cells);
        for (offset, target) in table.targets.iter().enumerate() {
            let address = self.address_slot();
            self.buffer.relocations.push(instruction::LabelAddress {
                slot: address,
                label: target.map_or(default, |case| labels[case]),
            });
            let cell = self.int32_literal(offset as i32).0;
            self.abi_void(
                KnownExtern::UIntArraySet.signature(),
                &[cells, cell, address],
            );
        }
        let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
        self.copy(truth, built);
        self.mark(&ready);
        let index = if table.first == 0 {
            int32
        } else {
            let first = self.int32_literal(table.first);
            self.int32_op("Subtraction", int32, first)
        };
        let zero = self.int32_literal(0).0;
        let below = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntLess.signature(), &[index.0, zero], below);
        let low = self.label();
        self.push(below);
        self.buffer.code.push(Instruction::JumpIfFalse(low));
        self.buffer.code.push(Instruction::Jump(default));
        self.mark(&low);
        let span = self.int32_literal(size).0;
        let inside = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntLess.signature(), &[index.0, span], inside);
        self.push(inside);
        self.buffer.code.push(Instruction::JumpIfFalse(default));
        let address = self.address_slot();
        self.abi_extern(
            KnownExtern::UIntArrayGet.signature(),
            &[cells, index.0],
            address,
        );
        self.buffer.code.push(Instruction::JumpIndirect(address));
        Ok(())
    }
}
