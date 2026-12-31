//! The Udon instruction IR, its peephole passes and the output of the heap and code sections.
//! It knows the HIR (for function identities) and nothing of how code is generated.
pub(crate) use typeudon_hir as hir;

pub mod array_lengths;
pub mod box_constants;
pub mod branch_inversion;
pub mod coalesce_cells;
pub mod cold_blocks;
pub mod common_subexpressions;
pub mod conditional_copies;
pub mod continuation_queue;
pub mod copies;
pub mod cost;
pub mod dead_arrays;
pub mod dead_cells;
pub mod facts;
pub(crate) mod flow;
pub use flow::{Access, access_at, accesses, resolves_calls};
pub use summaries::{BlockEffects, Calls, Summaries, summarize};
pub mod forward_copies;
pub mod frame_readonly;
pub mod hoist_array_loads;
pub mod jumps;
pub mod known_branches;
pub mod liveness;
pub mod loop_bound;
pub mod loop_recurrences;
pub mod merge_constants;
pub mod object_array_forward;
pub mod object_sites;
mod present_arrays;
pub mod result_coalesce;
pub mod return_addresses;
pub mod scalar_arrays;
pub mod segments;
pub mod share_temporaries;
mod shared_map;
pub mod sink_results;
mod site_set;
pub mod slicing;
mod slot_type;
pub use slot_type::SlotType;
mod claims;
pub mod summaries;
pub use claims::{Claim, Holds, code_mark, extern_claims};
pub mod unread_stores;
use anyhow::{Context, Result};
use std::fmt::Write;
use typeudon_fold_core::code::instruction_width;
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotId(pub usize);

/// What a heap cell is for. Passes read this instead of guessing from the symbol, which is only
/// the name the cell is printed with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotKind {
    /// A cell the compiler made for itself (temporary, constant, scratch, frame state). No other
    /// program reads it by name, so a pass may merge or share it.
    Internal,
    /// A cell that carries a serialized field or an entry-completion export, which the host reads
    /// by its name.
    Exported,
}

#[derive(Clone)]
pub struct HeapSlot {
    pub kind: SlotKind,
    pub symbol: String,
    pub ty: SlotType,
    pub initializer: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LabelId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Instruction {
    Label(LabelId),
    Push(SlotId),
    Copy,
    Extern(Signature, usize),
    Jump(LabelId),
    JumpIfFalse(LabelId),
    JumpIndirect(SlotId),
    Return,
    SaveFrame(crate::hir::FunctionId),
    RestoreFrame(crate::hir::FunctionId),
}

/// An extern's signature and the source construct whose evaluation calls it, for the source map.
/// The construct takes no part in comparison or hashing: a pass that compares or merges instructions
/// treats two calls of one extern alike wherever they came from, so the program it emits does not
/// depend on the source positions. Why not a separate side table: passes rebuild, splice and reorder
/// the instruction vector, and only the instruction itself survives all of them.
/// The spelling itself belongs to the one canonical signature registry, indexed by `id`; a call
/// carries only its own proofs, origin and identity number.
#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub origin: hir::Origin,
    /// The proof ranges, allocated only for the test mode that records them.
    claims: Option<Box<SignatureClaims>>,
    id: typeudon_externs::SignatureId,
    flags: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SignatureClaims(pub(crate) Box<[claims::Claim]>);

// Why a bit per proof rather than a bool each: the call is stored in every EXTERN instruction,
// so the flags share one byte instead of one byte each.
/// The compiler proved the result of this call, an Int32 sum, to be zero or more. A fact about
/// the values the call computes, so it holds for every instruction that computes them again.
const NON_NEGATIVE: u8 = 1 << 0;
/// The call cannot fault: the array it measures is present.
const INFALLIBLE: u8 = 1 << 1;
/// The call is on a path the program takes only for an exceptional input, so a pass that
/// runs it ahead of that path's test would charge every other input for it.
const EXCEPTIONAL: u8 = 1 << 2;
/// The call reads a cell at a fixed index of an object or array descriptor, whose layout
/// holds the index, so the only way it faults is an absent receiver.
const IN_RANGE: u8 = 1 << 3;
/// The call reads a field or an element whose type excludes `null` and `undefined`, so what it
/// returns is a reference to an object that is there. A fact about the values the call
/// computes, so it holds for every instruction that computes them again.
const PRESENT: u8 = 1 << 4;
/// The call reads a field of a receiver whose layout is the only one the field's type was
/// taken from, so the cell holds that representation for every object that reaches the read,
/// wherever the read runs. A receiver that a test narrowed from a union lacks this: the same
/// offset holds another representation in another arm.
const EXACT: u8 = 1 << 5;
/// The call is a test the compiler proved to answer false: the reference test of a guard,
/// whose removal waits until cells are shared.
const NEVER: u8 = 1 << 6;

impl Signature {
    pub fn as_str(&self) -> &str {
        typeudon_externs::signature_text(self.id)
    }

    /// The canonical number of this extern spelling.
    pub fn id(&self) -> typeudon_externs::SignatureId {
        self.id
    }

    /// The extern `name` called by the construct that calls this one, for a pass that replaces
    /// one extern with another that does the same work.
    pub fn replaced_by(&self, name: &str) -> Self {
        Self {
            origin: self.origin,
            ..Self::from(name)
        }
    }

    pub fn known(&self) -> Option<typeudon_externs::KnownExtern> {
        typeudon_externs::signature_known(self.id)
    }

    /// This call with its result marked zero or more by the range proof of the source.
    pub fn proven_non_negative(self) -> Self {
        self.proven(NON_NEGATIVE)
    }

    /// This call, known to fault never, so a pass may drop it when its result is unread.
    pub fn proven_infallible(self) -> Self {
        self.proven(INFALLIBLE)
    }

    /// This call, on a path taken only for an exceptional input.
    pub fn on_exceptional_path(self) -> Self {
        self.proven(EXCEPTIONAL)
    }

    pub fn is_exceptional(&self) -> bool {
        self.has_flag(EXCEPTIONAL)
    }

    /// This call, known to read a cell inside the layout of its receiver, which is present wherever
    /// the call runs.
    pub fn proven_in_range(self) -> Self {
        self.proven(IN_RANGE)
    }

    /// This call, known to return a reference that is there: the type of the field or element it
    /// reads excludes `null` and `undefined`.
    pub fn proven_present(self) -> Self {
        self.proven(PRESENT)
    }

    /// This call, known to read a field whose representation is the same in every object that
    /// reaches it.
    pub fn proven_exact(self) -> Self {
        self.proven(EXACT)
    }

    /// This call, a test known to answer false.
    pub fn proven_false(self) -> Self {
        self.proven(NEVER)
    }

    fn proven(mut self, flag: u8) -> Self {
        self.flags |= flag;
        self
    }

    fn has_flag(&self, flag: u8) -> bool {
        self.flags & flag != 0
    }

    /// This call as it runs ahead of the branches that each made `members`, where nothing a
    /// branch proved holds. Why `exact` stays: it holds wherever the read runs. Why `present` only
    /// beside it: of a receiver a test narrowed, the field's type says nothing on other paths. Why
    /// every flag is cleared explicitly: a new mark has to say whether it holds there.
    pub(crate) fn ahead_of(&self, members: &[&Self]) -> Self {
        let exact = members.iter().all(|member| member.is_exact());
        let mut flags = 0;
        if exact {
            flags |= EXACT;
            if members.iter().all(|member| member.is_present()) {
                flags |= PRESENT;
            }
        }
        Self {
            origin: self.origin,
            claims: None,
            id: self.id,
            flags,
        }
    }

    pub fn is_false(&self) -> bool {
        self.has_flag(NEVER)
    }

    pub fn is_exact(&self) -> bool {
        self.has_flag(EXACT)
    }

    pub fn is_present(&self) -> bool {
        self.has_flag(PRESENT)
    }

    pub fn is_in_range(&self) -> bool {
        self.has_flag(IN_RANGE)
    }

    pub fn is_infallible(&self) -> bool {
        self.has_flag(INFALLIBLE)
    }

    pub fn is_non_negative(&self) -> bool {
        self.has_flag(NON_NEGATIVE)
    }
}

impl std::ops::Deref for Signature {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl std::borrow::Borrow<str> for Signature {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl From<&str> for Signature {
    fn from(name: &str) -> Self {
        Self {
            id: typeudon_externs::intern_signature(name),
            ..Self::default()
        }
    }
}

impl From<String> for Signature {
    fn from(name: String) -> Self {
        Self {
            id: typeudon_externs::intern_owned_signature(name),
            ..Self::default()
        }
    }
}

impl PartialEq for Signature {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Signature {}

impl std::hash::Hash for Signature {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl PartialEq<str> for Signature {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Signature {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl std::fmt::Display for Signature {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct LabelAddress {
    pub slot: SlotId,
    pub label: LabelId,
}

pub fn resolve_addresses(
    code: &[Instruction],
    heap: &mut [HeapSlot],
    relocations: &[LabelAddress],
) -> Result<()> {
    let mut address = 0u32;
    let mut labels = HashMap::default();
    for instruction in code {
        match instruction {
            Instruction::Label(label) => {
                debug_assert!(!labels.contains_key(label));
                labels.insert(*label, address);
            }
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                anyhow::bail!("unlowered recursive frame operation")
            }
            _ => {}
        }
        address = address
            .checked_add(width(instruction))
            .context("Udon code exceeds UInt32 address space")?;
    }
    for relocation in relocations {
        let address = labels
            .get(&relocation.label)
            .expect("return target was emitted");
        let slot = &mut heap[relocation.slot.0];
        debug_assert_eq!(slot.ty, SlotType::UINT32);
        slot.initializer = Some(address.to_string());
    }
    Ok(())
}

/// The bytes an instruction takes in the program: a label takes none, `COPY` has no operand.
pub(crate) fn width(instruction: &Instruction) -> u32 {
    match instruction {
        Instruction::Label(_) => 0,
        Instruction::Copy => instruction_width(false),
        _ => instruction_width(true),
    }
}

/// The address of each `EXTERN` whose construct is known, with that construct, in address order.
/// Call after `resolve_addresses` succeeded, which proves every address fits.
pub fn extern_sites(code: &[Instruction]) -> Vec<(u32, hir::Origin)> {
    let mut address = 0u32;
    let mut sites = Vec::new();
    for instruction in code {
        if let Instruction::Extern(signature, _) = instruction
            && signature.origin.start < signature.origin.end
        {
            sites.push((address, signature.origin));
        }
        address += width(instruction);
    }
    sites
}

pub fn eliminate_fallthrough_jumps(code: &mut Vec<Instruction>) {
    let mut following_labels = HashSet::default();
    let mut kept = Vec::with_capacity(code.len());
    for instruction in code.drain(..).rev() {
        match &instruction {
            Instruction::Label(label) => {
                following_labels.insert(*label);
            }
            Instruction::Jump(label) if following_labels.contains(label) => continue,
            _ => following_labels.clear(),
        }
        kept.push(instruction);
    }
    kept.reverse();
    *code = kept;
}

// Canonicalize after instruction-removing passes: they can make previously
// distinct labels share an address. The first label of a run also preserves the entry.
// An exported label is rendered under its name, so it is never merged away. The last exported
// label of a run names the shared instruction; earlier exports jump directly to it. This gives
// each export its own address without adding a jump to internal branches or return addresses.
pub fn coalesce_labels(
    code: &mut Vec<Instruction>,
    relocations: &mut [LabelAddress],
    exported: &ExportLabels<'_>,
) {
    let mut aliases = HashMap::default();
    let mut kept = HashSet::default();
    let mut run: Vec<LabelId> = Vec::new();
    let mut separate_exports = false;
    let mut settle = |run: &mut Vec<LabelId>| {
        let first = run.first().copied();
        let canonical = run
            .iter()
            .rev()
            .copied()
            .find(|label| exported.names.contains_key(label))
            .or(first);
        for label in run.drain(..) {
            aliases.insert(label, canonical.unwrap_or(label));
            if Some(label) == canonical || exported.names.contains_key(&label) {
                kept.insert(label);
                separate_exports |= Some(label) != canonical;
            }
        }
    };
    for instruction in code.iter() {
        match instruction {
            Instruction::Label(label) => run.push(*label),
            _ => settle(&mut run),
        }
    }
    settle(&mut run);
    code.retain(|instruction| match instruction {
        Instruction::Label(label) => kept.contains(label),
        _ => true,
    });
    for instruction in code.iter_mut() {
        match instruction {
            Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                *label = aliases[label];
            }
            _ => {}
        }
    }
    for relocation in relocations {
        relocation.label = aliases[&relocation.label];
    }
    // Rebuild only when distinct export addresses are needed. Each retained
    // alias gets a trampoline to the canonical label, in linear time.
    if separate_exports {
        let original = std::mem::take(code);
        code.reserve(original.len() + exported.names.len());
        for instruction in original {
            if let Instruction::Label(label) = instruction {
                code.push(Instruction::Label(label));
                if aliases[&label] != label {
                    code.push(Instruction::Jump(aliases[&label]));
                }
            } else {
                code.push(instruction);
            }
        }
    }
}

/// An exported event label and the name it is rendered under.
pub type EntryLabel<'a> = (LabelId, &'a str);

/// One index per ordered export list. Only the list determines declaration order;
/// a label with multiple names is still rendered under its first name.
#[derive(Default)]
pub struct ExportLabels<'a> {
    ordered: &'a [EntryLabel<'a>],
    names: HashMap<LabelId, &'a str>,
}

impl<'a> ExportLabels<'a> {
    pub fn new(ordered: &'a [EntryLabel<'a>]) -> Self {
        let mut names = HashMap::with_capacity_and_hasher(ordered.len(), Default::default());
        for &(label, name) in ordered {
            names.entry(label).or_insert(name);
        }
        Self { ordered, names }
    }

    pub fn ordered(&self) -> &[EntryLabel<'a>] {
        self.ordered
    }
}

pub fn render(code: &[Instruction], heap: &[HeapSlot], entries: &ExportLabels<'_>) -> String {
    let mut output = String::new();
    render_into(&mut output, code, heap, entries).expect("writing to a String cannot fail");
    output
}

pub fn render_into(
    output: &mut impl Write,
    code: &[Instruction],
    heap: &[HeapSlot],
    entries: &ExportLabels<'_>,
) -> std::fmt::Result {
    for instruction in code {
        match instruction {
            Instruction::Label(label) => match entries.names.get(label) {
                Some(name) => writeln!(output, "    {name}:"),
                None => writeln!(output, "    __branch_{}:", label.0),
            },
            Instruction::Push(slot) => writeln!(output, "        PUSH, {}", heap[slot.0].symbol),
            Instruction::Copy => writeln!(output, "        COPY"),
            Instruction::Extern(signature, _) => {
                writeln!(output, "        EXTERN, \"{signature}\"")
            }
            Instruction::Jump(label) => match entries.names.get(label) {
                Some(name) => writeln!(output, "        JUMP, {name}"),
                None => writeln!(output, "        JUMP, __branch_{}", label.0),
            },
            Instruction::JumpIfFalse(label) => match entries.names.get(label) {
                Some(name) => writeln!(output, "        JUMP_IF_FALSE, {name}"),
                None => writeln!(output, "        JUMP_IF_FALSE, __branch_{}", label.0),
            },
            Instruction::JumpIndirect(slot) => {
                writeln!(output, "        JUMP_INDIRECT, {}", heap[slot.0].symbol)
            }
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                unreachable!("frame operations must be lowered before rendering")
            }
            // The end jump documented on the public VRChat page "Udon VM and Assembly".
            Instruction::Return => writeln!(output, "        JUMP, 0xFFFFFFFC"),
        }?;
    }
    Ok(())
}

/// Whether the caller may dispatch onto a rayon pool. A leaf pass forks only when no pool
/// already runs it, so parallelism is taken at the outermost dispatch (the emitter, the
/// segment transform) and nested forks cannot multiply the windows, side tables or stacks
/// in flight past what that dispatch admitted. Why not a budget hold for these passes: they
/// keep no tables the budget counts, their working sets are part-sized pieces of the program
/// they were handed, and the outermost dispatch — a bounded number of segments, or this
/// thread alone — is what bounds how many run at once. The one pass that does hold counted
/// memory (`coalesce_cells`) admits before dispatch and says so itself.
pub(crate) fn may_fork() -> bool {
    rayon::current_thread_index().is_none()
}

/// Ranges of `code` for work that runs on every core, cut at labels. A range after the first
/// starts one past the label it was cut at, and every range but the last ends just past the
/// label that starts the next one, so a label is seen by the range that precedes it and an
/// instruction by exactly one range.
pub(crate) fn label_parts(code: &[Instruction]) -> Vec<std::ops::Range<usize>> {
    let size = code
        .len()
        .div_ceil(rayon::current_num_threads() * 4)
        .max(4096);
    let mut ranges = Vec::new();
    let mut start = 0;
    let mut begin = 0;
    while start < code.len() {
        let mut cut = (start + size).min(code.len());
        while cut < code.len() && !matches!(code[cut], Instruction::Label(_)) {
            cut += 1;
        }
        ranges.push(begin..(cut + 1).min(code.len()));
        begin = cut + 1;
        start = cut;
    }
    ranges
}
