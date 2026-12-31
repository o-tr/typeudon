//! Which carriers the two operands of an equality test are compared in: a cell that already
//! answers it, the storage of a string field, an Int64 or Int32 cell, or the value itself.
//! Why one module: `a === b`, `switch (a) { case b: }` and an element search ask one question, and
//! each choosing carriers for itself could answer it differently. The comparison of two values is
//! `equality` in `nullable.rs`.
use super::*;

/// The left operand of an equality test, read once for all the tests that follow it.
pub(super) struct Compared<'e> {
    expression: &'e Expr,
    operator: BinaryOperator,
    operand: Operand,
    number_as: NumberAs,
}

enum Operand {
    /// Not read: each test is against a string literal and is answered where the operand lives.
    InPlace,
    /// A bigint in an Int64 cell, as every operand it is tested against is.
    Int64(ScalarValue),
    Read(ReadOperand),
}

#[derive(Clone, Copy)]
struct ReadOperand {
    value: Value,
    /// The Number and the Int32 cell it is an exact view of.
    int32: Option<(SlotId, SlotId)>,
    /// The payload and the Int32 cell of the element read that gave the value.
    element: Option<(SlotId, SlotId)>,
}

fn string_literal(expression: &Expr) -> bool {
    matches!(expression.direct_literal(), Some(Literal::String(_)))
}

impl Compared<'_> {
    /// The value, unless it is held in another carrier.
    pub(super) fn value(&self) -> Option<Value> {
        match self.operand {
            Operand::Read(read) => Some(read.value),
            Operand::InPlace | Operand::Int64(_) => None,
        }
    }
}

impl Emitter<'_> {
    /// `left operator right`, or `None` for an operator that is not an equality test.
    pub(super) fn equality_expression(
        &mut self,
        expression: &Expr,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<ScalarValue>> {
        if !operator.is_equality() {
            return Ok(None);
        }
        // Why swapped: equality is symmetric and a literal has no effect, so a literal written
        // first is the operand tested against, as it is when written second.
        let (left, right) = if string_literal(left) {
            (right, left)
        } else {
            (left, right)
        };
        let compared = self.hold_compared(operator, left, &[right])?;
        self.compare_held(&compared, right, Some(expression))
            .map(Some)
    }

    /// Reads the operand that `tests` are compared with, in the carrier they all allow.
    pub(super) fn hold_compared<'e>(
        &mut self,
        operator: BinaryOperator,
        expression: &'e Expr,
        tests: &[&Expr],
    ) -> Result<Compared<'e>> {
        let all = |test: &dyn Fn(&Expr) -> bool| !tests.is_empty() && tests.iter().all(|t| test(t));
        let number_as = if self.optimize_number_inputs
            && self.int32_exact(expression)
            && all(&|test| self.int32_exact(test))
        {
            NumberAs::Int32
        } else {
            NumberAs::Natural
        };
        let in_place = operator.is_strict_equality()
            && all(&|test| {
                string_literal(test)
                    && (self
                        .string_parameter_test(operator, expression, test)
                        .is_some()
                        || self.serialized_string_field(expression).is_some())
            });
        let int64 = self.int64_comparable(expression) && all(&|test| self.int64_comparable(test));
        let operand = if in_place {
            Operand::InPlace
        } else if int64 {
            let value = self.int64_value(expression)?;
            // Why once for all tests: the first that writes is evaluated before any later one.
            let writer = tests
                .iter()
                .find(|test| !analysis::effects::reads_only(test));
            Operand::Int64(match writer {
                Some(test) => self.int64_kept(value, test),
                None => value,
            })
        } else {
            Operand::Read(self.read_compared(expression, operator, number_as)?)
        };
        Ok(Compared {
            expression,
            operator,
            operand,
            number_as,
        })
    }

    /// Restores the Int32 view of a held operand. Why: a statement forgets which Int32 cell a
    /// Double was made from, and a `switch` tests its later cases after the body of an earlier one.
    pub(super) fn restore_compared(&mut self, compared: &Compared) {
        match compared.operand {
            Operand::Read(ReadOperand {
                int32: Some((number, cell)),
                ..
            }) => self.slots.views.record_int32(number, cell),
            Operand::Read(_) | Operand::InPlace | Operand::Int64(_) => {}
        }
    }

    /// The outcome of the test of a held operand against `test`. `site` is the comparison itself
    /// where it is an expression of the program, which the ranges may decide.
    pub(super) fn compare_held(
        &mut self,
        compared: &Compared,
        test: &Expr,
        site: Option<&Expr>,
    ) -> Result<ScalarValue> {
        let operator = compared.operator;
        match compared.operand {
            Operand::InPlace => {
                if let Some(answer) =
                    self.string_parameter_test(operator, compared.expression, test)
                {
                    return Ok(answer);
                }
                // The exported payload of a serialized string is authoritative and String equality
                // is null-safe, so a string literal needs neither the presence refresh nor the tag.
                let stored = self
                    .serialized_string_field(compared.expression)
                    .context("an operand compared in place is a serialized string field")?;
                let literal = self.expression(test)?;
                self.equality(operator, stored.into(), literal)
            }
            Operand::Int64(left) => {
                let right = self.int64_value(test)?;
                self.equality(operator, left.into(), right.into())
            }
            Operand::Read(left) => {
                let right = self.read_compared(test, operator, compared.number_as)?;
                if let Some(site) = site
                    && let Some(decided) = self.decided_comparison(site, left.value, right.value)
                {
                    return Ok(decided);
                }
                let element = if left.value.ty.nullable() {
                    left.element
                } else {
                    right.element
                };
                self.equality_reading(operator, left.value, right.value, element)
            }
        }
    }

    fn read_compared(
        &mut self,
        expression: &Expr,
        operator: BinaryOperator,
        number_as: NumberAs,
    ) -> Result<ReadOperand> {
        let (value, element) = if operator.is_strict_equality() {
            self.expression_and_int32_element(expression, number_as)?
        } else {
            (self.expression_as(expression, false, number_as)?, None)
        };
        let int32 = value.plain().ok().and_then(|number| {
            self.int32_source(number)
                .map(|cell| (number.slot, cell.slot))
        });
        Ok(ReadOperand {
            value,
            int32,
            element,
        })
    }

    /// Jumps to `differ` unless the element of a search is the needle: by `===`, and where
    /// `nan_matches` (SameValueZero) also when both are `NaN`, the only value that differs from
    /// itself.
    pub(super) fn require_same_element(
        &mut self,
        element: Value,
        needle: Value,
        nan_matches: bool,
        differ: LabelId,
    ) -> Result<()> {
        // Widened here so that the comparison and the `NaN` tests read one Double.
        let [element, needle] = [element, needle].map(|value| {
            value
                .plain_scalar()
                .map_or(value, |scalar| self.widen_single(scalar).into())
        });
        let equal = self.equality(BinaryOperator::StrictEquality, element, needle)?;
        let numbers = [element, needle].map(|value| {
            // Why a view excludes it: the Double of an Int32 cell is never `NaN`.
            value
                .plain_scalar()
                .filter(|number| number.kind == ScalarKind::Number && !self.has_int32_view(*number))
        });
        let (true, [Some(element), Some(needle)]) = (nan_matches, numbers) else {
            self.push(equal.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(differ));
            return Ok(());
        };
        let (matched, both_nan) = (self.label(), self.label());
        self.push(equal.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(both_nan));
        self.buffer.code.push(Instruction::Jump(matched));
        self.mark(&both_nan);
        for value in [element, needle] {
            let nan = self.scalar_binary(BinaryOperator::StrictInequality, value, value)?;
            self.push(nan.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(differ));
        }
        self.mark(&matched);
        Ok(())
    }
}
