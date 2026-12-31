//! The loop that looks for a value among the elements of an array, whatever holds them.
use super::*;
use typeudon_externs::KnownExtern;

/// Which positions a search visits, in the order it visits them.
#[derive(Clone, Copy)]
pub(super) enum SearchOrder {
    /// Up from `first` while below `end`.
    Up {
        first: integer::Int32Value,
        end: integer::Int32Value,
    },
    /// Down from `first` to zero.
    Down { first: integer::Int32Value },
}

impl Emitter<'_> {
    pub(super) fn array_search_order(
        &mut self,
        length: integer::Int32Value,
        from: Option<Value>,
        from_end: bool,
    ) -> Result<SearchOrder> {
        let first = if let Some(value) = from {
            // Explicit undefined starts at zero even for lastIndexOf. Clamp that zero too:
            // on an empty array the last valid upper bound is -1.
            let input = self.search_position(value)?;
            let mode = if from_end {
                slice::IndexMode::RelativeLast
            } else {
                slice::IndexMode::Relative
            };
            let count = self.int32_number(length);
            let position = self.slice_index(input, count, mode)?;
            self.bounded_int32(position)
        } else if from_end {
            let one = self.int32_literal(1);
            let last = self.int32_temporary();
            self.abi_extern(KnownExtern::IntSub.signature(), &[length.0, one.0], last.0);
            last
        } else {
            self.int32_literal(0)
        };
        Ok(if from_end {
            SearchOrder::Down { first }
        } else {
            SearchOrder::Up { first, end: length }
        })
    }

    pub(super) fn search_in_prefix(&mut self, order: SearchOrder, end: i32) -> Result<SearchOrder> {
        Ok(match order {
            SearchOrder::Up { first, .. } => SearchOrder::Up {
                first,
                end: self.int32_literal(end),
            },
            SearchOrder::Down { first } => {
                let last = self.int32_literal(end - 1);
                SearchOrder::Down {
                    first: self.cap_int32(first, last)?,
                }
            }
        })
    }

    fn search_position(&mut self, value: Value) -> Result<ScalarValue> {
        let number = match search_contract::search_position(value)? {
            search_contract::SearchPosition::Omitted => return Ok(self.number_literal(0.0)),
            search_contract::SearchPosition::Present(number) => number,
        };
        if !value.ty.undefined {
            return Ok(self.widen_number_backed(number));
        }
        let input = self.temporary(ScalarKind::Number);
        let zero = self.number_literal(0.0);
        self.copy(zero.slot, input.slot);
        let done = self.label();
        let present = self.is_present(value);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let number = self.widen_number_backed(number);
        self.copy(number.slot, input.slot);
        self.mark(&done);
        Ok(input)
    }

    /// The first position of `order` at which `test` falls through, or -1. `test` reads the
    /// element there and jumps to its label when that is not the one looked for.
    pub(super) fn search_elements(
        &mut self,
        order: SearchOrder,
        test: impl FnOnce(&mut Self, integer::Int32Value, LabelId) -> Result<()>,
    ) -> Result<integer::Int32Value> {
        let (first, bound, comparison, step) = match order {
            SearchOrder::Up { first, end } => {
                (first, end, KnownExtern::IntLess, KnownExtern::IntAdd)
            }
            SearchOrder::Down { first } => (
                first,
                self.int32_literal(0),
                KnownExtern::IntGreaterEqual,
                KnownExtern::IntSub,
            ),
        };
        let found = self.int32_temporary();
        let none = self.int32_literal(-1);
        self.copy(none.0, found.0);
        let index = self.int32_temporary();
        self.copy(first.0, index.0);
        let (head, next, end) = (self.label(), self.label(), self.label());
        self.mark(&head);
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(comparison.signature(), &[index.0, bound.0], more.slot);
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        test(self, index, next)?;
        self.copy(index.0, found.0);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&next);
        // Going up, the index was below an Int32 length; going down, it was not below zero:
        // neither step leaves the Int32 range.
        let one = self.int32_literal(1);
        self.abi_extern(step.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(found)
    }

    /// A search produces either its nonnegative Int32 position or -1. The Boolean
    /// consumer needs neither the Number carrier nor any change to the search itself.
    pub(super) fn search_found(&mut self, found: integer::Int32Value) -> Result<ScalarValue> {
        let integer = ScalarValue {
            slot: found.0,
            kind: ScalarKind::UdonInt,
        };
        let zero = ScalarValue {
            slot: self.int32_literal(0).0,
            kind: ScalarKind::UdonInt,
        };
        let signature = KnownExtern::IntGreaterEqual.signature();
        if self.require_implemented(signature).is_ok() {
            return Ok(self.extern_value(signature, &[integer, zero], ScalarKind::Boolean));
        }
        // A compile-time answer needs no runtime capability.
        if let Some(folded) = self.fold_extern(signature, &[integer.slot, zero.slot])
            && folded.kind == ScalarKind::Boolean
        {
            return Ok(folded);
        }
        // A target may expose only the Double comparison used by the old array or
        // string lowering. Both tests are equivalent for a search result; use
        // the canonical scalar signatures and whichever of those the target admits.
        let number = self.int32_number(found);
        let mut refusal = None;
        for (operator, bound) in [
            (BinaryOperator::GreaterEqualThan, 0.0),
            (BinaryOperator::StrictInequality, -1.0),
        ] {
            let (signature, kind) =
                binary_signature(operator, ScalarKind::Number, ScalarKind::Number)?;
            let bound = self.number_literal(bound);
            match self.require_implemented(&signature) {
                Ok(()) => return Ok(self.extern_value(&signature, &[number, bound], kind)),
                Err(error) => {
                    if let Some(folded) = self.fold_extern(&signature, &[number.slot, bound.slot])
                        && folded.kind == kind
                    {
                        return Ok(folded);
                    }
                    refusal = Some(error);
                }
            }
        }
        Err(refusal.expect("both equivalent search comparisons were refused"))
    }

    /// Prepare the checked scalar needle once, before the scan. A Number element can
    /// compare the exact Number-backed native carriers without a conversion of its storage.
    /// Other element kinds require their own carrier, as the search's type authority specifies.
    pub(super) fn search_scalar_needle(
        &mut self,
        element: ScalarKind,
        needle: ScalarValue,
    ) -> Result<ScalarValue> {
        search_contract::require_search_needle(element, needle.kind)?;
        Ok(if element == ScalarKind::Number {
            self.widen_number_backed(needle)
        } else {
            needle
        })
    }
}
