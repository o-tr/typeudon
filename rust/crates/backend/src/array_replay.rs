//! The instructions that rebuild, in a replay, the arrays a folded run left behind.

use crate::instruction::SlotType;
use crate::{Artifact, HeapEntry};
use std::collections::HashMap;
use typeudon_externs::KnownExtern;
use typeudon_fold_core::udon_type::UdonType;
use typeudon_fold_vm::{ArrayElement, ArrayWrite, Fold, Write};

/// Instructions the replay of the arrays of `fold` runs: an allocation for each, a copy for each
/// slot that shares an array, and for the elements that the allocation does not already provide
/// either a store each or one copy of them all.
pub(crate) fn array_replay_steps(fold: &Fold) -> u64 {
    3 * (fold.arrays.len() + fold.nulls.len() + usize::from(!fold.boxed.is_empty())) as u64
        + 8 * fold.boxed.len() as u64
        + 3 * fold.array_aliases.len() as u64
        + fold
            .arrays
            .iter()
            .map(|array| match copied_elements(array) {
                Some(_) => 4,
                None => 4 * stored(array).count() as u64,
            })
            .sum::<u64>()
}

/// The fewest stores worth one copy of the whole array instead. Why not every array: the copy costs
/// what one store does, but its constant spells every element, the defaults too.
const MIN_COPIED_STORES: usize = 8;

/// The header text of all the elements of `array`, when the replay copies them from one constant.
fn copied_elements(array: &ArrayWrite) -> Option<String> {
    // Why only these: the header has no array initializer of another type.
    let zero = match SlotType::parse(&array.element_ty) {
        SlotType::DOUBLE => "0000000000000000",
        SlotType::INT32 => "0",
        SlotType::BOOLEAN => "false",
        _ => return None,
    };
    if stored(array).count() < MIN_COPIED_STORES {
        return None;
    }
    let values = array
        .elements
        .iter()
        .map(|element| match element {
            ArrayElement::Default => Some(zero),
            ArrayElement::Scalar(scalar) => Some(scalar.value.as_str()),
            ArrayElement::Array(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(values.join(","))
}

/// The elements to store, by index. Typed arrays start at the default of their element type;
/// an array of references starts null, so a stored number is never the default.
fn stored(array: &ArrayWrite) -> impl Iterator<Item = (usize, &ArrayElement)> {
    let typed = SlotType::parse(&array.element_ty) != SlotType::OBJECT;
    array
        .elements
        .iter()
        .enumerate()
        .filter(move |(_, element)| match element {
            ArrayElement::Default => false,
            ArrayElement::Scalar(scalar) => !(typed && is_default(scalar)),
            ArrayElement::Array(_) => true,
        })
}

/// Whether the initializer text is the zero of its type. Why parse instead of comparing text: a
/// float initializer spells its bits as hex and an integer one may carry a sign or leading zeros.
fn is_default(scalar: &Write) -> bool {
    UdonType::named(&scalar.ty).is_some_and(|row| (row.spells_zero)(&scalar.value))
}

/// One instruction of a replay, naming the slots it pushes.
pub(crate) enum ReplayOp {
    Push(String),
    Copy,
    /// A call and how many operands precede it.
    Extern(String, usize),
}

/// The instructions that allocate the arrays of `fold`, copy the slots that share one and fill in
/// the elements, with every operand a constant named from `prefix`. Each slot it adds is declared through `declare` with its type.
pub(crate) fn array_replay_ops(
    artifact: &mut Artifact,
    declare: &mut dyn FnMut(&str, &str),
    prefix: &str,
    fold: &Fold,
) -> Vec<ReplayOp> {
    let slots: Vec<String> = fold
        .arrays
        .iter()
        .map(|array| match array.temporary {
            true => format!("{prefix}_{}", array.symbol),
            false => array.symbol.clone(),
        })
        .collect();
    for (array, slot) in fold.arrays.iter().zip(&slots) {
        if array.temporary {
            declare(slot, &array.ty);
        }
    }
    if !fold.boxed.is_empty() {
        declare(&format!("{prefix}_box"), "SystemObjectArray");
    }
    for (index, (_, ty)) in fold.nulls.iter().enumerate() {
        declare(&format!("{prefix}_null_{index}"), ty);
    }
    let mut constants: HashMap<(String, String), String> = HashMap::new();
    let mut constant = |ty: &str, value: String| {
        let next = format!("{prefix}_const_{}", constants.len());
        constants
            .entry((ty.to_string(), value.clone()))
            .or_insert_with(|| {
                declare(&next, ty);
                artifact
                    .heap
                    .push(HeapEntry::replayed(next.clone(), ty.into(), value));
                next
            })
            .clone()
    };
    let mut code = Vec::new();
    // Why a copy of a declared slot: a header cannot spell a null string, and a copy keeps the
    // declared type of the source, which is the target's own.
    for (index, (symbol, _)) in fold.nulls.iter().enumerate() {
        code.extend([
            ReplayOp::Push(format!("{prefix}_null_{index}")),
            ReplayOp::Push(symbol.clone()),
            ReplayOp::Copy,
        ]);
    }
    // Why an array of references: reading an element into an Object slot leaves the slot typed
    // Object, as the run did, where a copy of the constant would retype it.
    if !fold.boxed.is_empty() {
        const ARRAY: &str = "SystemObjectArray";
        let holder = format!("{prefix}_box");
        let length = constant("SystemInt32", fold.boxed.len().to_string());
        code.extend([
            ReplayOp::Push(length),
            ReplayOp::Push(holder.clone()),
            ReplayOp::Extern(
                typeudon_externs::signature(ARRAY, "ctor", &["SystemInt32"], ARRAY),
                2,
            ),
        ]);
        for (index, write) in fold.boxed.iter().enumerate() {
            let position = constant("SystemInt32", index.to_string());
            let value = constant(&write.ty, write.value.clone());
            code.extend([
                ReplayOp::Push(holder.clone()),
                ReplayOp::Push(position.clone()),
                ReplayOp::Push(value),
                ReplayOp::Extern(
                    typeudon_externs::signature(
                        ARRAY,
                        "Set",
                        &["SystemInt32", "SystemObject"],
                        "SystemVoid",
                    ),
                    3,
                ),
                ReplayOp::Push(holder.clone()),
                ReplayOp::Push(position),
                ReplayOp::Push(write.symbol.clone()),
                ReplayOp::Extern(
                    typeudon_externs::signature(ARRAY, "Get", &["SystemInt32"], "SystemObject"),
                    3,
                ),
            ]);
        }
    }
    for (array, slot) in fold.arrays.iter().zip(&slots) {
        let ty = &array.ty;
        let length = constant("SystemInt32", array.elements.len().to_string());
        code.push(ReplayOp::Push(length));
        code.push(ReplayOp::Push(slot.clone()));
        code.push(ReplayOp::Extern(
            typeudon_externs::signature(ty, "ctor", &["SystemInt32"], ty),
            2,
        ));
    }
    // Why a lookup: the owner of an alias may be a temporary array, declared under its prefixed name.
    let declared: HashMap<&str, &String> = fold
        .arrays
        .iter()
        .zip(&slots)
        .map(|(array, slot)| (array.symbol.as_str(), slot))
        .collect();
    for (from, to) in &fold.array_aliases {
        code.push(ReplayOp::Push(
            declared
                .get(from.as_str())
                .map_or(from, |slot| *slot)
                .clone(),
        ));
        code.push(ReplayOp::Push(to.clone()));
        code.push(ReplayOp::Copy);
    }
    for (array, slot) in fold.arrays.iter().zip(&slots) {
        if let Some(values) = copied_elements(array) {
            let source = constant(&array.ty, values);
            let length = constant("SystemInt32", array.elements.len().to_string());
            code.extend([
                ReplayOp::Push(source),
                ReplayOp::Push(slot.clone()),
                ReplayOp::Push(length),
                ReplayOp::Extern(KnownExtern::ArrayCopyArrayArrayInt32.signature().into(), 3),
            ]);
            continue;
        }
        for (index, element) in stored(array) {
            let position = constant("SystemInt32", index.to_string());
            let value = match element {
                ArrayElement::Scalar(scalar) => constant(&scalar.ty, scalar.value.clone()),
                ArrayElement::Array(child) => slots[*child].clone(),
                ArrayElement::Default => continue,
            };
            code.push(ReplayOp::Push(slot.clone()));
            code.push(ReplayOp::Push(position));
            code.push(ReplayOp::Push(value));
            code.push(ReplayOp::Extern(
                typeudon_externs::signature(
                    &array.ty,
                    "Set",
                    &["SystemInt32", &array.element_ty],
                    "SystemVoid",
                ),
                3,
            ));
        }
    }
    code
}
