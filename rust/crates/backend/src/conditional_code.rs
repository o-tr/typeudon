//! Retain directly nested conditional code as fragments until its outermost merge.
//! This avoids copying and rewriting the complete descendant instruction list at every level.
use super::*;

struct Fragment {
    instructions: Vec<Instruction>,
    origin: typeudon_hir::Origin,
    forward: Option<(SlotId, SlotId)>,
}

#[derive(Default)]
pub(super) struct ConditionalCode {
    fragments: HashMap<LabelId, Fragment>,
}

impl ConditionalCode {
    pub(super) fn defer(
        &mut self,
        instructions: &mut Vec<Instruction>,
        start: usize,
        marker: LabelId,
        origin: typeudon_hir::Origin,
    ) {
        let fragment = Fragment {
            instructions: instructions.split_off(start),
            origin,
            forward: None,
        };
        assert!(self.fragments.insert(marker, fragment).is_none());
        instructions.push(Instruction::Label(marker));
    }

    pub(super) fn forward(&mut self, instructions: &mut [Instruction], from: SlotId, to: SlotId) {
        for instruction in instructions {
            match instruction {
                Instruction::Push(slot) if *slot == from => *slot = to,
                Instruction::Label(label) => {
                    if let Some(fragment) = self.fragments.get_mut(label) {
                        assert!(fragment.forward.replace((from, to)).is_none());
                    }
                }
                _ => {}
            }
        }
    }

    pub(super) fn finish(
        &mut self,
        instructions: &mut Vec<Instruction>,
        start: usize,
        origin: typeudon_hir::Origin,
    ) {
        if self.fragments.is_empty() {
            return;
        }
        let root = instructions.split_off(start);
        self.append(root, instructions, origin, &mut HashMap::default());
        assert!(self.fragments.is_empty());
    }

    fn append(
        &mut self,
        fragment: Vec<Instruction>,
        output: &mut Vec<Instruction>,
        origin: typeudon_hir::Origin,
        forwards: &mut HashMap<SlotId, SlotId>,
    ) {
        for mut instruction in fragment {
            match &mut instruction {
                Instruction::Label(label) => {
                    if let Some(child) = self.fragments.remove(label) {
                        let child_origin = if child.origin.start < child.origin.end {
                            child.origin
                        } else {
                            origin
                        };
                        // Inner forwards happen before outer ones. The destination is fresh,
                        // so resolving its outer forward when entering the fragment is enough.
                        let saved = child.forward.map(|(from, to)| {
                            let to = forwards.get(&to).copied().unwrap_or(to);
                            (from, forwards.insert(from, to))
                        });
                        self.append(child.instructions, output, child_origin, forwards);
                        if let Some((from, previous)) = saved {
                            if let Some(previous) = previous {
                                forwards.insert(from, previous);
                            } else {
                                forwards.remove(&from);
                            }
                        }
                        continue;
                    }
                }
                Instruction::Push(slot) => {
                    if let Some(to) = forwards.get(slot) {
                        *slot = *to;
                    }
                }
                Instruction::Extern(signature, _)
                    if signature.origin.start >= signature.origin.end
                        && origin.start < origin.end =>
                {
                    signature.origin = origin;
                }
                _ => {}
            }
            output.push(instruction);
        }
    }
}
