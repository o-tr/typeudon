//! Branches on an inverted comparison instead of skipping over a jump.
//!
//! `if (a < b) goto X` is emitted as `t = a < b; jump-if-false skip; jump X; skip:`. When the
//! comparison has an exact complement in the catalog, `t = a >= b; jump-if-false X` reaches the
//! same places with one instruction less per executed branch.
//!
//! A test that leaves a loop and falls into the jump back to its top, `jump-if-false exit; jump
//! top`, is inverted the same way into `jump-if-false top; jump exit`: the iterations that
//! continue take one instruction less, and the one that leaves pays the jump the other form
//! saved. A loop that runs once pays one instruction more, so only a jump to a label above it
//! is taken for the hot side.
//!
//! A loop that tests at its top and jumps back from its end pays that jump on every iteration.
//! The back edge instead repeats the test, inverted, and branches into the body: `jump top`
//! becomes `t = a >= b; jump-if-false body; jump exit`. An iteration that continues takes one
//! instruction less; the one that leaves takes as many as before.
//!
//! Why not floating orderings: `!(a < b)` differs from `a >= b` when an operand is NaN. Floating
//! equality and inequality are complements even for NaN, as are integer orderings and equality,
//! and String equality and inequality.
//!
//! The cell `t` then holds the complement, so the rewrite applies only to a cell whose every
//! occurrence is the result of such a comparison and the test that reads it right away: nothing
//! can observe the changed value.
//!
//! A condition that is not such a comparison is left unchanged: negating an arbitrary boolean
//! needs an extern call and more instructions than the single jump the branch skips, and a
//! comparison result read elsewhere cannot change value. Floating orderings, reference identity
//! tests and host predicates without a declared complement have no exact complement either, and
//! a label addressed between the branch and its skipped jump keeps that jump's address.
use super::facts::{Parts, Unit};
use super::*;
use crate::flow::access_at;

/// A complement can replace the comparison only when the selected target also admits that exact
/// extern. The original comparison has already been admitted.
fn inverse(signature: &str, supported: Option<fn(&str) -> bool>) -> Option<&'static str> {
    typeudon_externs::inverse_comparison(signature)
        .filter(|inverse| supported.is_none_or(|supports| supports(inverse)))
}

/// The comparison cell and signature when a comparison, its test and a jump that follows the
/// test start at `index` (the first `push` of the comparison); the jump goes to a label above.
fn back_edge<'a>(
    code: &'a [Instruction],
    index: usize,
    above: &HashSet<LabelId>,
    supported: Option<fn(&str) -> bool>,
) -> Option<(SlotId, &'a Signature)> {
    match code.get(index..index + 7)? {
        [
            Instruction::Push(_),
            Instruction::Push(_),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
            Instruction::Push(tested),
            Instruction::JumpIfFalse(_),
            Instruction::Jump(target),
        ] if result == tested
            && above.contains(target)
            && inverse(signature, supported).is_some() =>
        {
            Some((*result, signature))
        }
        _ => None,
    }
}

/// The position of the extern when a comparison, its test and a jump over which the test skips
/// start at `index` (the first `push` of the comparison). Any labels between the jump and the
/// instruction it skips stand for the same address and all stay.
fn site(
    code: &[Instruction],
    index: usize,
    supported: Option<fn(&str) -> bool>,
) -> Option<(SlotId, &Signature)> {
    match code.get(index..index + 7)? {
        [
            Instruction::Push(_),
            Instruction::Push(_),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
            Instruction::Push(tested),
            Instruction::JumpIfFalse(skip),
            Instruction::Jump(_),
        ] if result == tested && inverse(signature, supported).is_some() => {
            let mut after = index + 7;
            let mut skipped = false;
            while let Some(Instruction::Label(label)) = code.get(after) {
                skipped |= label == skip;
                after += 1;
            }
            skipped.then_some((*result, signature))
        }
        _ => None,
    }
}

/// The position and cell of the operand an `EXTERN` at `index` writes, when it has exactly one.
fn output(
    code: &[Instruction],
    index: usize,
    extern_inputs: &HashMap<String, usize>,
) -> Option<(usize, SlotId)> {
    let Instruction::Extern(signature, _) = &code[index] else {
        return None;
    };
    // Why not a void member: `inputs` answers zero for it to say that any operand may be written,
    // so its single operand would pass for a result cell although the member reads it.
    if !super::facts::effect(signature).returns
        || super::facts::effect(signature).writes_input_operand()
    {
        return None;
    }
    let access = access_at(code, index, extern_inputs)?;
    let mut writes = access.writes();
    match (access.known, writes.next(), writes.next()) {
        (true, Some(slot), None) => Some((index - 1, slot)),
        _ => None,
    }
}

/// Whether a comparison result cell is only ever written by an extern and tested at once by the
/// branch that follows it. Why not require one test per cell: result cells are shared between
/// tests once the cells are coalesced, and every such use is a write followed by its own test.
fn scratch_cells(
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
) -> Vec<bool> {
    let mut scratch: Vec<bool> = heap
        .iter()
        .map(|cell| !exported.contains(cell.symbol.as_str()))
        .collect();
    let mut written = vec![false; code.len()];
    for index in 0..code.len() {
        if let Some((at, _)) = output(code, index, extern_inputs) {
            written[at] = true;
        }
    }
    for (index, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::JumpIndirect(slot) => scratch[slot.0] = false,
            Instruction::Push(slot) if !written[index] => {
                let tested = matches!(code.get(index + 1), Some(Instruction::JumpIfFalse(_)))
                    && index > 0
                    && output(code, index - 1, extern_inputs).is_some_and(|(_, out)| out == *slot);
                if !tested {
                    scratch[slot.0] = false;
                }
            }
            _ => {}
        }
    }
    scratch
}

/// The exit label and the comparison cell and signature when the test of a loop starts at
/// `index`, the instruction after its label (the first `push` of the comparison).
fn top_test(
    code: &[Instruction],
    index: usize,
    supported: Option<fn(&str) -> bool>,
) -> Option<(LabelId, SlotId, &Signature)> {
    match code.get(index..index + 6)? {
        [
            Instruction::Push(_),
            Instruction::Push(_),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
            Instruction::Push(tested),
            Instruction::JumpIfFalse(exit),
        ] if result == tested && inverse(signature, supported).is_some() => {
            Some((*exit, *result, signature))
        }
        _ => None,
    }
}

/// Repeats the top test of each loop at the back edge that jumps to it.
fn rotate(
    code: &mut Vec<Instruction>,
    labels: &mut usize,
    scratch: &[bool],
    supported: Option<fn(&str) -> bool>,
) {
    let mut tops = HashMap::<LabelId, usize>::default();
    for index in 0..code.len() {
        if let Instruction::Label(label) = code[index]
            && let Some((_, result, _)) = top_test(code, index + 1, supported)
            && scratch[result.0]
        {
            tops.insert(label, index + 1);
        }
    }
    if tops.is_empty() {
        return;
    }
    // The label of the body is the one after the test when there is one, else a new one.
    let mut bodies = HashMap::<usize, LabelId>::default();
    let mut added = HashSet::<usize>::default();
    let mut seen = HashSet::<LabelId>::default();
    let mut edges = Vec::<(usize, usize)>::new();
    for (index, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::Label(label) => {
                seen.insert(*label);
            }
            Instruction::Jump(target) if seen.contains(target) => {
                if let Some(&test) = tops.get(target) {
                    edges.push((index, test));
                }
            }
            _ => {}
        }
    }
    if edges.is_empty() {
        return;
    }
    for &(_, test) in &edges {
        bodies
            .entry(test)
            .or_insert_with(|| match code.get(test + 6) {
                Some(Instruction::Label(label)) => *label,
                _ => {
                    added.insert(test + 6);
                    let label = LabelId(*labels);
                    *labels += 1;
                    label
                }
            });
    }
    // Why precomputed: the code is rebuilt in one pass, so every copy comes from the original.
    let replacements: Vec<Vec<Instruction>> = edges
        .iter()
        .map(|&(_, test)| {
            let (exit, result, signature) =
                top_test(code, test, supported).expect("a recorded test");
            let inverted = signature.replaced_by(inverse(signature, supported).unwrap());
            vec![
                code[test].clone(),
                code[test + 1].clone(),
                Instruction::Push(result),
                Instruction::Extern(inverted, 3),
                Instruction::Push(result),
                Instruction::JumpIfFalse(bodies[&test]),
                Instruction::Jump(exit),
            ]
        })
        .collect();
    let mut rotated = Vec::with_capacity(code.len() + edges.len() * 7 + bodies.len());
    let mut edge = 0;
    for (index, instruction) in code.drain(..).enumerate() {
        // Why before the replacement: a loop with an empty body has its back edge right after
        // the test, and the body label belongs in front of the repeated test then.
        if added.contains(&index) {
            rotated.push(Instruction::Label(bodies[&(index - 6)]));
        }
        if edge < edges.len() && edges[edge].0 == index {
            rotated.extend(replacements[edge].iter().cloned());
            edge += 1;
            continue;
        }
        rotated.push(instruction);
    }
    *code = rotated;
}

/// Rewrites one comparison branch that skips a jump when its complement is admitted and its
/// result cell is scratch. Returns whether the jump following it can be removed.
fn rewrite_site(
    code: &mut [Instruction],
    index: usize,
    scratch: &[bool],
    supported: Option<fn(&str) -> bool>,
) -> bool {
    let Some((result, signature)) = site(code, index, supported) else {
        return false;
    };
    if !scratch[result.0] {
        return false;
    }
    let inverted = signature.replaced_by(inverse(signature, supported).unwrap());
    let Instruction::Jump(target) = code[index + 6] else {
        return false;
    };
    code[index + 3] = Instruction::Extern(inverted, 3);
    code[index + 5] = Instruction::JumpIfFalse(target);
    true
}

/// Retargets every branch that skips over a single jump inside the code it is given, without
/// rotating loops. Call again after a pass that exposes such a branch (for example by removing
/// labels between the branch and the jump).
pub fn retarget(unit: &mut Unit, supported: Option<fn(&str) -> bool>) -> bool {
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        ..
    } = unit.edit();
    let scratch = scratch_cells(code, heap, exported, extern_inputs);
    let mut removed = vec![false; code.len()];
    let mut changed = false;
    for index in 0..code.len() {
        if rewrite_site(code, index, &scratch, supported) {
            removed[index + 6] = true;
            changed = true;
        }
    }
    if changed {
        let mut position = 0;
        code.retain(|_| {
            position += 1;
            !removed[position - 1]
        });
    }
    changed
}

pub fn invert(unit: &mut Unit, supported: Option<fn(&str) -> bool>) {
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        labels,
        ..
    } = unit.edit();
    let scratch = scratch_cells(code, heap, exported, extern_inputs);
    let mut removed = vec![false; code.len()];
    let mut changed = false;
    let mut above = HashSet::default();
    for index in 0..code.len() {
        if let Instruction::Label(label) = code[index] {
            above.insert(label);
        }
        if site(code, index, supported).is_none()
            && let Some((result, signature)) = back_edge(code, index, &above, supported)
            && scratch[result.0]
        {
            let inverted = signature.replaced_by(inverse(signature, supported).unwrap());
            let (Instruction::JumpIfFalse(exit), Instruction::Jump(top)) =
                (code[index + 5].clone(), code[index + 6].clone())
            else {
                continue;
            };
            code[index + 3] = Instruction::Extern(inverted, 3);
            code[index + 5] = Instruction::JumpIfFalse(top);
            code[index + 6] = Instruction::Jump(exit);
            changed = true;
            continue;
        }
        if rewrite_site(code, index, &scratch, supported) {
            removed[index + 6] = true;
            changed = true;
        }
    }
    if changed {
        let mut position = 0;
        code.retain(|_| {
            position += 1;
            !removed[position - 1]
        });
    }
    // Why after the removals: the scratch cells do not depend on positions, the loops do.
    rotate(code, labels, &scratch, supported);
}
