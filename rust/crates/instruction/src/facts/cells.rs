//! Facts about a cell that hold wherever it is read, whatever path reached the read.
use crate::flow::{accesses, written_flags};
use crate::{HashMap, HashSet, HeapSlot, Instruction, LabelAddress, SlotId, SlotType};
use typeudon_externs::KnownExtern;
use typeudon_externs::{Scalar, Ty};
use typeudon_hir::literals::{NegativeZero, int32_value};

/// The value a constant cell holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Const {
    Int32(i32),
    Boolean(bool),
    /// The bits of the Double, so that `-0` and `+0` stay apart.
    Double(u64),
}

impl Const {
    /// The value a cell of that type starts with, if it is one this module knows.
    pub fn initial(cell: &HeapSlot) -> Option<Self> {
        let text = cell.initializer.as_deref()?;
        match cell.ty {
            SlotType::INT32 => text.parse().ok().map(Self::Int32),
            SlotType::BOOLEAN => text.parse().ok().map(Self::Boolean),
            // Why radix 16: a Double initializer is its bits as hex text, not a decimal literal.
            SlotType::DOUBLE => u64::from_str_radix(text, 16).ok().map(Self::Double),
            _ => None,
        }
    }
}

/// The cells that nothing in `code` writes and the host does not name: they hold their initial
/// value wherever they are read. Why a relocation counts as a write: it stores a return address
/// into its cell before the code runs.
pub fn constant_cells(
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
    relocations: &[LabelAddress],
) -> Vec<bool> {
    let mut written = written_flags(code, extern_inputs, heap.len());
    for relocation in relocations {
        written[relocation.slot.0] = true;
    }
    heap.iter()
        .zip(written)
        .map(|(cell, written)| !written && !exported.contains(cell.symbol.as_str()))
        .collect()
}

/// The constant a cell holds, from the flags of `constant_cells`.
pub fn constant(heap: &[HeapSlot], flags: &[bool], cell: SlotId) -> Option<Const> {
    if flags.get(cell.0).copied().unwrap_or(false) {
        Const::initial(&heap[cell.0])
    } else {
        None
    }
}

/// The whole number, inside Int32, that a constant cell holds as an Int32: an Int32, a boolean as
/// 0 or 1, or a Double with that value. A fraction, NaN or a larger number is not one.
pub fn int_literal(heap: &[HeapSlot], flags: &[bool], cell: SlotId) -> Option<i32> {
    match constant(heap, flags, cell)? {
        Const::Int32(value) => Some(value),
        Const::Boolean(value) => Some(i32::from(value)),
        Const::Double(bits) => {
            let value = f64::from_bits(bits);
            int32_value(value, NegativeZero::Zero).filter(|value| *value != i32::MIN)
        }
    }
}

/// The `Int32` cells whose every write is a converted byte, an `&` with such a cell or a
/// non-negative literal, a right shift of one, or a copy of one, and whose initial value is not
/// negative: they hold zero or more wherever they are read, whatever path reached the read. The
/// cells that start non-negative are narrowed to a fixed point, so a cell written from itself
/// stays.
pub fn non_negative_cells(
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
) -> Vec<bool> {
    /// Where a cell's value comes from at one write.
    enum Source {
        Always,
        Copy(SlotId),
        Either(Vec<SlotId>),
        /// The value is the operand's, or a whole number between it and zero from above.
        Through(SlotId),
        Unknown,
    }
    let mut holds: Vec<bool> = heap
        .iter()
        .map(|slot| {
            !exported.contains(slot.symbol.as_str())
                && match slot.ty {
                    SlotType::INT32 => slot
                        .initializer
                        .as_deref()
                        .is_none_or(|text| text.parse::<i32>().is_ok_and(|value| value >= 0)),
                    // A Double initializer spells the bits of the number.
                    SlotType::DOUBLE => slot.initializer.as_deref().is_none_or(|text| {
                        u64::from_str_radix(text, 16).is_ok_and(|bits| f64::from_bits(bits) >= 0.0)
                    }),
                    SlotType::BYTE | SlotType::Known(Ty::Scalar(Scalar::UInt16)) => true,
                    _ => false,
                }
        })
        .collect();
    let mut writes = Vec::<(SlotId, Source)>::new();
    for access in accesses(code, 0..code.len(), extern_inputs) {
        match &code[access.end] {
            Instruction::Copy => writes.extend(
                access
                    .writes()
                    .zip(access.reads())
                    .map(|(to, from)| (to, Source::Copy(from))),
            ),
            Instruction::Extern(signature, _) => {
                let operands: Vec<SlotId> = access.cells().collect();
                let read = operands.len() - access.writes().count();
                for (at, output) in operands.iter().enumerate().skip(read) {
                    let source = match signature.known() {
                        Some(KnownExtern::ByteToInt)
                        | Some(KnownExtern::WordToInt)
                        | Some(KnownExtern::ByteToDouble)
                            if at == read =>
                        {
                            Source::Always
                        }
                        Some(KnownExtern::IntAnd) if at == read && read == 2 => {
                            Source::Either(operands[..2].to_vec())
                        }
                        Some(KnownExtern::IntShiftRight)
                        | Some(KnownExtern::IntToDouble)
                        | Some(KnownExtern::DoubleToInt)
                            if at == read && !operands.is_empty() =>
                        {
                            Source::Through(operands[0])
                        }
                        _ => Source::Unknown,
                    };
                    writes.push((*output, source));
                }
            }
            _ => {}
        }
    }
    loop {
        let mut changed = false;
        for (slot, source) in &writes {
            let keeps = match source {
                Source::Always => true,
                Source::Copy(from) | Source::Through(from) => holds[from.0],
                Source::Either(from) => from.iter().any(|from| holds[from.0]),
                Source::Unknown => false,
            };
            if holds[slot.0] && !keeps {
                holds[slot.0] = false;
                changed = true;
            }
        }
        if !changed {
            return holds;
        }
    }
}
