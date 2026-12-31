//! Remove only void continuations whose entire remaining path is a return.
use super::*;

#[derive(Clone)]
pub(super) struct Site {
    pub caller: FunctionId,
    pub caller_return: SlotId,
    pub continuation: LabelId,
    pub continuation_address: SlotId,
    pub address_copy: LabelId,
    pub save: Option<LabelId>,
    pub restore: Option<LabelId>,
}

pub(super) fn eliminate(
    code: &mut Vec<Instruction>,
    relocations: &mut Vec<instruction::LabelAddress>,
    sites: &[Site],
) {
    let labels: HashMap<_, _> = code
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            if let Instruction::Label(label) = op {
                Some((*label, i))
            } else {
                None
            }
        })
        .collect();
    let jumped: HashSet<_> = code
        .iter()
        .filter_map(|op| match op {
            Instruction::Jump(label) | Instruction::JumpIfFalse(label) => Some(*label),
            _ => None,
        })
        .collect();
    let mut addressed: HashMap<LabelId, Vec<SlotId>> = HashMap::default();
    for relocation in relocations.iter() {
        addressed
            .entry(relocation.label)
            .or_default()
            .push(relocation.slot);
    }
    let mut removed = HashSet::default();
    let mut unused_addresses = HashSet::default();
    // Internal anchors must not become barriers for later copy optimizations.
    for site in sites {
        for marker in [Some(site.address_copy), site.save, site.restore]
            .into_iter()
            .flatten()
        {
            if !jumped.contains(&marker) && !addressed.contains_key(&marker) {
                removed.extend(labels.get(&marker).copied());
            }
        }
    }
    for site in sites {
        // Captured expressions move as instruction vectors, and may be discarded.
        // Numeric offsets recorded during emission cannot identify their calls.
        let Some(&continuation_position) = labels.get(&site.continuation) else {
            continue;
        };
        let Some(&copy_marker) = labels.get(&site.address_copy) else {
            continue;
        };
        let save = site.save.map(|marker| labels[&marker] + 1);
        let restore = site.restore.map(|marker| labels[&marker] + 1);
        // An independently referenced continuation may still need its own pop.
        if site
            .restore
            .is_some_and(|marker| jumped.contains(&marker) || addressed.contains_key(&marker))
            || jumped.contains(&site.continuation)
            || addressed
                .get(&site.continuation)
                .is_some_and(|slots| slots.iter().any(|slot| *slot != site.continuation_address))
        {
            continue;
        }
        let mut visited = HashSet::default();
        let mut position = continuation_position;
        let mut restored = false;
        let tail = loop {
            if !visited.insert(position) {
                break false;
            }
            match code.get(position) {
                Some(Instruction::Label(_)) => position += 1,
                Some(Instruction::Jump(label)) => position = labels[label],
                Some(Instruction::RestoreFrame(caller))
                    if Some(position) == restore && *caller == site.caller && !restored =>
                {
                    restored = true;
                    position += 1;
                }
                Some(Instruction::JumpIndirect(slot)) => {
                    break *slot == site.caller_return && restored == restore.is_some();
                }
                _ => break false,
            }
        };
        if !tail {
            continue;
        }
        // Argument/receiver snapshots precede this COPY and stay in their
        // original order. Self-recursion deliberately copies the slot to itself.
        code[copy_marker + 1] = Instruction::Push(site.caller_return);
        removed.extend(save);
        removed.extend(restore);
        unused_addresses.insert(site.continuation_address);
    }
    let mut position = 0;
    code.retain(|_| {
        let keep = !removed.contains(&position);
        position += 1;
        keep
    });
    relocations.retain(|address| !unused_addresses.contains(&address.slot));
}
