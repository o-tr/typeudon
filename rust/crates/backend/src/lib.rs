mod admission;
mod admission_carriers;
mod admission_operands;
mod admission_places;
mod admission_stores;
mod array;
mod array_replay;
mod assigned_locals;
mod async_await;
mod async_budget_input;
mod async_budget_safety;
mod async_jobs;
mod async_snapshot_slots;
mod bigint;
mod builtin;
mod bundle_work;
pub use bundle_work::BundleWork;
mod call_analysis;
mod call_stack;
mod calls;
mod claims;
mod completion;
mod conditional_code;
mod construction;
mod constructor_state;
mod convert;
mod copy_gains;
mod crossing;
pub use crossing::{ScalarArrayResultProof, WireContracts};
mod deferral;
mod expr_types;
mod expression_contract;
mod expressions;
mod external;
mod external_array;
mod facts;
mod frame_liveness;
mod frame_storage;
mod frame_unchanged;
mod inlining;
pub mod pipeline;
mod range_retry;
mod receivers;
mod refusals;
pub use divergence::Warning;
use facts::ProgramFacts;
use std::sync::Arc;
use typeudon_fold_vm::{FrameProtocol, Rebuilt};
use typeudon_hir::{HashMap, HashSet};
mod fold;
mod fold_bindings;
mod frames;
mod helper_links;
mod opaque;
mod place_facts;
mod places;
mod primitives;
mod promise_cell;
mod statements;
mod storage;
mod switch_table;
mod view_tag_search;
use crate::analysis::{
    array_extents, array_layout, array_loops, array_mutation, call_graph, completion_flow,
    element_values, exception_flow, grid_rows, integer_range, integer_ranges, proof,
    reference_parameters, refine,
};
use completion::{Destination, Finalizer};
mod byte_array;
mod byte_words;
mod direct_entry;
mod divergence;
mod element_search;
mod entry_completion;
mod equality;
mod int32_counter;
mod int32_fields;
mod int32_locals;
mod int32_saturating;
mod int32_wrapping;
mod int64_bigints;
mod integer;
mod list;
mod map;
mod map_contract;
mod math;
mod mathf;
mod mixed;
mod module;
mod module_calls;
mod native;
mod native_array;
mod nullable;
mod number_predicates;
mod numeric;
mod numeric_contract;
mod numeric_prices;
mod object;
mod operators;
mod parallel;
mod parallel_move;
mod scalar_summaries;
mod search_contract;
mod segment_passes;
mod site_ranges;
mod sliced_passes;
mod slot_views;
mod storage_census;
mod uint32_locals;
#[cfg(feature = "expansion-counter")]
pub use scalar_summaries::{
    expansions, reset_expansions, reset_stored_entries, reset_summary_visits, stored_entries,
    summary_visits,
};
mod ids;
mod listing;
mod signatures;
mod slice;
mod slice_trace;
#[doc(hidden)]
pub use slice_trace::SliceTraceReport;
mod start_fold;
mod store_facts;
pub use store_facts::{ArrayAppendKind, StoreFact, StoreFacts, StoreRefusal, StoreUnknown};
pub use store_fit::StoreBoundary;
mod store_fit;
mod string;
mod string_tests;
mod system_array;
mod tail_calls;
mod template;
mod typed_array;
mod typed_array_contract;
mod udon_converters;
mod udon_int;
mod value;
use hir::*;
use instruction::SlotId;
use instruction::{HeapSlot, Instruction, LabelId, SlotKind, SlotType};
use serde::{Deserialize, Serialize};
use typeudon_analysis as analysis;
use typeudon_hir as hir;
use typeudon_instruction as instruction;
use typeudon_semantics as semantics;

#[derive(Debug, Deserialize)]
pub struct HeapEntry {
    pub symbol: String,
    #[serde(rename = "type")]
    pub ty: String,
    /// The initializer text. For a string with a lone surrogate it is empty and `units` holds it.
    pub value: String,
    /// The code units of a string initializer that a `String` cannot hold, written as `\uXXXX`.
    #[serde(skip)]
    pub units: Option<Vec<u16>>,
}

impl Serialize for HeapEntry {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{Error as _, SerializeStruct as _};
        let mut entry = serializer.serialize_struct("HeapEntry", 3)?;
        entry.serialize_field("symbol", &self.symbol)?;
        entry.serialize_field("type", &self.ty)?;
        match &self.units {
            Some(units) => {
                let raw = serde_json::value::RawValue::from_string(ascii_json_string(units))
                    .map_err(S::Error::custom)?;
                entry.serialize_field("value", &raw)?;
            }
            None => entry.serialize_field("value", &self.value)?,
        }
        entry.end()
    }
}

use typeudon_fold_core::initializer::{
    decode as decode_string_initializer, escape_text as escape_string_initializer,
    from_units as lone_surrogate_initializer,
};

impl HeapEntry {
    /// An entry for a constant a fold replays, whose String text is in initializer form.
    pub(crate) fn replayed(symbol: String, ty: String, value: String) -> Self {
        let (value, units) = if SlotType::parse(&ty) == SlotType::STRING {
            decode_string_initializer(value)
        } else {
            (value, None)
        };
        Self {
            symbol,
            ty,
            value,
            units,
        }
    }
}

#[derive(Debug)]
pub struct BehaviourReference {
    pub field: String,
    /// The type id prefix (`identity#Class(`, or `&identity#Interface(`) the behaviour needs.
    pub type_id: String,
}

#[derive(Debug)]
pub struct OwnerField {
    pub field: String,
    /// The type id prefix (`identity#Class(`) of the class the field is typed as.
    pub type_id: String,
}

#[derive(Debug)]
pub struct SubBehaviour {
    pub field: String,
    pub class: String,
    pub type_id_prefix: String,
}

/// A serialized string field that the Inspector may set to one of a closed list of strings.
#[derive(Debug)]
pub struct StringChoices {
    pub field: String,
    pub values: Vec<Vec<u16>>,
}

#[derive(Debug)]
pub struct Artifact {
    pub bundle_work: Option<Box<BundleWork>>,
    /// Whether this is a sub-behaviour rather than a root program.
    pub sub_behaviour: bool,
    /// The UASM program: the body of the `.tasm` after its header.
    pub assembly: String,
    pub heap: Vec<HeapEntry>,
    /// The sync mode the behaviour class declares for its component, when it declares one.
    pub behaviour_sync_mode: Option<&'static str>,
    /// The class of the program this one is a variant of, set by the batch for a derived program
    /// and written to the header so the importer does not look for a stub of its own name.
    pub specializes: Option<String>,
    /// The C# namespace the behaviour class declares for its generated U# stub.
    pub behaviour_namespace: Option<String>,
    /// The `@SubBehaviour()` fields: the exported variable and the program (class, plus `.<namespace>` when declared) of the child behaviour that
    /// the importer creates and assigns to it.
    pub children: Vec<SubBehaviour>,
    /// The exported variable the importer fills with the behaviour that owns this program as a
    /// sub-behaviour (`@Owner`) and the class that variable is typed as, when the class declares one.
    pub owner: Option<OwnerField>,
    /// The serialized string fields whose type is a union of string literals, with those literals.
    pub string_choices: Vec<StringChoices>,
    /// What the Unity importer checks before a build: the behaviour each Inspector field holds,
    /// and the calls this program makes of a behaviour of each type id prefix.
    pub references: Vec<BehaviourReference>,
    pub calls: Vec<typeudon_hir::BehaviourCallAbi>,
    /// The exported signatures that admit only callers which proved the arrays they hand over free
    /// of holes. The type id in `heap` already has their form.
    pub hole_free_exports: Vec<String>,
    pub wire_contracts: WireContracts,
    /// Exact proof of the selected provider wrapper's result positions.
    pub scalar_array_result_proofs: Vec<ScalarArrayResultProof>,
    /// Behaviour of the emitted program that differs between Mono and IL2CPP; reported to the author,
    /// never written into the `.tasm`.
    pub warnings: Vec<Warning>,
    /// The address of each `EXTERN` and the span, in the text the program was lowered from, of
    /// the construct that calls it, in address order: what a source map is made from.
    pub extern_sites: Vec<(u32, typeudon_hir::Origin)>,
    /// The proven facts a test run checks, in address order; empty unless the compile asked
    /// for them (`Diagnostics::claims`).
    pub claims: Vec<(u32, instruction::Claim)>,
    /// Whether emitted code outside the Number printer source called a function of it
    /// (`Program::number_helpers`). When false, the printer was linked for a conversion whose text
    /// a proof named, and nothing of the program needs it.
    pub number_helpers_called: bool,
}

impl Artifact {
    /// The result guarantees of the actually published signatures. Both the
    /// final type id and the batch export catalog consume this projection.
    pub fn result_presence_signatures(&self) -> Vec<String> {
        let mut signatures: Vec<_> = self
            .scalar_array_result_proofs
            .iter()
            .filter_map(|proof| {
                let input = self.hole_free_exports.contains(&proof.signature);
                match (input, proof.requires_hole_free_arguments) {
                    (true, _) => Some(typeudon_hir::hole_free_signature(&proof.signature)),
                    (false, false) => Some(proof.signature.clone()),
                    (false, true) => None,
                }
            })
            .collect();
        signatures.sort_unstable();
        signatures.dedup();
        signatures
    }
}

/// The parts of a TASM document that surround its already assembled program.
pub struct TasmFrame {
    header: String,
    pub trailer: String,
}

impl TasmFrame {
    pub fn sections<'a>(&'a self, assembly: &'a str) -> [&'a str; 3] {
        [&self.header, assembly, &self.trailer]
    }
}

impl Artifact {
    /// The `tasm/v3` document: a JSON header between `---` fences, then the UASM. The
    /// header is indented so each heap entry is one line; JSON cannot hold a raw line
    /// break, so no header line can be mistaken for a fence.
    pub fn render(&self) -> String {
        self.tasm_frame().sections(&self.assembly).concat()
    }

    pub fn tasm_frame(&self) -> TasmFrame {
        let mut members = vec![format!("  \"schemaVersion\": \"{TASM_SCHEMA}\"")];
        if self.sub_behaviour {
            members.push("  \"subBehaviour\": true".to_owned());
        }
        let mut behaviour = Vec::new();
        if let Some(namespace) = &self.behaviour_namespace {
            behaviour.push(format!(
                "\"namespace\": {}",
                ascii_json_string(&namespace.encode_utf16().collect::<Vec<_>>())
            ));
        }
        if let Some(class) = &self.specializes {
            behaviour.push(format!(
                "\"specializes\": {}",
                ascii_json_string(&class.encode_utf16().collect::<Vec<_>>())
            ));
        }
        if let Some(mode) = self.behaviour_sync_mode {
            behaviour.push(format!("\"syncMode\": \"{mode}\""));
        }
        if !behaviour.is_empty() {
            members.push(format!("  \"behaviour\": {{{}}}", behaviour.join(", ")));
        }
        if let Some(owner) = &self.owner {
            members.push(format!(
                "  \"owner\": {{\"field\":{},\"typeId\":{}}}",
                ascii_json_string(&owner.field.encode_utf16().collect::<Vec<_>>()),
                ascii_json_string(&owner.type_id.encode_utf16().collect::<Vec<_>>()),
            ));
        }
        if !self.children.is_empty() {
            let entries = self.children.iter().map(|child| {
                format!(
                    "{{\"field\":{},\"program\":{}}}",
                    ascii_json_string(&child.field.encode_utf16().collect::<Vec<_>>()),
                    ascii_json_string(&child.class.encode_utf16().collect::<Vec<_>>()),
                )
            });
            members.push(json_list("children", entries));
        }
        if !self.string_choices.is_empty() {
            let entries = self.string_choices.iter().map(|choices| {
                let values: Vec<String> = choices
                    .values
                    .iter()
                    .map(|value| ascii_json_string(value))
                    .collect();
                format!(
                    "{{\"field\":{},\"values\":[{}]}}",
                    ascii_json_string(&choices.field.encode_utf16().collect::<Vec<_>>()),
                    values.join(","),
                )
            });
            members.push(json_list("choices", entries));
        }
        if !self.references.is_empty() {
            let entries = self.references.iter().map(|reference| {
                format!(
                    "{{\"field\":{},\"typeId\":{}}}",
                    ascii_json_string(&reference.field.encode_utf16().collect::<Vec<_>>()),
                    ascii_json_string(&reference.type_id.encode_utf16().collect::<Vec<_>>()),
                )
            });
            members.push(json_list("references", entries));
        }
        if !self.calls.is_empty() {
            let text = |value: &str| ascii_json_string(&value.encode_utf16().collect::<Vec<_>>());
            let entries = self.calls.iter().map(|call| {
                let accepted: Vec<String> = call
                    .wire_requirements()
                    .iter()
                    .map(|each| text(each))
                    .collect();
                format!(
                    "{{\"target\":{},\"method\":{},\"accepted\":[{}]}}",
                    text(&call.target_prefix),
                    text(&call.label),
                    accepted.join(","),
                )
            });
            members.push(json_list("calls", entries));
        }
        let heap = self
            .heap
            .iter()
            .map(|entry| serde_json::to_string(entry).expect("a heap entry is serializable"));
        members.push(json_list("heap", heap));
        let header = format!("---\n{{\n{}\n}}\n---\n", members.join(",\n"));
        let mut trailer = String::new();
        // Only the test mode that asked for claims has any: a section after the code, which no
        // loader of the program reads.
        if !self.claims.is_empty() {
            use std::fmt::Write;
            trailer.push_str(CLAIMS_HEADER);
            for (address, claim) in &self.claims {
                let when = if claim.after { "after" } else { "before" };
                writeln!(
                    trailer,
                    "{address} {} {when} {}",
                    claim.operand, claim.holds
                )
                .expect("writing to a string cannot fail");
            }
        }
        TasmFrame { header, trailer }
    }
}

/// The `tasm` schema the compiler writes.
pub const TASM_SCHEMA: &str = "tasm/v3";

/// The line that opens the claims of a test run, after the code.
const CLAIMS_HEADER: &str = "--- claims\n";

fn json_list(key: &str, entries: impl Iterator<Item = String>) -> String {
    let lines: Vec<String> = entries.map(|entry| format!("    {entry}")).collect();
    if lines.is_empty() {
        format!("  \"{key}\": []")
    } else {
        format!("  \"{key}\": [\n{}\n  ]", lines.join(",\n"))
    }
}

/// What decided a comparison of two Numbers while it was lowered.
#[derive(Clone, Copy)]
enum DecidedBy {
    /// The values both operands are known to hold in this lowering.
    Values,
    /// The ranges of its operands.
    Ranges,
}

/// The options that steer code generation; the compiler builds them from its own.
#[derive(Clone, Copy, Debug)]
pub struct EmitOptions<'a> {
    pub slice_budget: Option<u32>,
    /// With a budget: the milliseconds an event may run before its slice ends. The budget is
    /// then the instructions between two readings of the clock.
    pub slice_time_ms: Option<u32>,
    pub observe_return: bool,
    pub optimize: bool,
    /// Optional target capability predicate. The ordinary compiler has no target allowlist.
    pub extern_supported: Option<fn(&str) -> bool>,
    /// Leave every call to run at run time instead of replacing it, or `_start`, with its result.
    /// Why an option: it is the only way to compile the same source without folding, which the
    /// differential against the unfolded program needs as its reference.
    pub no_fold: bool,
    /// What the passes that bound themselves by it (the sharing and slicing analyses) read.
    pub budget: &'a typeudon_hir::budget::CompilationBudget,
    /// Where the passes report the optimizations they decline and their census rows.
    pub diagnostics: &'a typeudon_hir::diagnostics::Diagnostics,
    /// How hard the range solve searches the loops at first; `Effort::Innermost` where absent.
    /// A refused emission that skipped a loop search gets one `Effort::Full` retry.
    pub relation_effort: Option<typeudon_hir::effort::Effort>,
}
impl Default for EmitOptions<'_> {
    fn default() -> Self {
        Self {
            slice_budget: None,
            slice_time_ms: None,
            observe_return: false,
            optimize: false,
            extern_supported: None,
            no_fold: false,
            budget: typeudon_hir::budget::CompilationBudget::unlimited(),
            diagnostics: typeudon_hir::diagnostics::Diagnostics::disabled(),
            relation_effort: None,
        }
    }
}
use anyhow::{Context, Result, bail, ensure};
use call_analysis::{FrameContract, ValueContract};
use deferral::{Ledger, ProofRule};
use signatures::{binary_signature, unary_signature};
use std::sync::Mutex;
use value::{ArrayBounds, ArrayDensity, Place as StoragePlace, ScalarValue, Value};
type Scope = HashMap<BindingId, Option<StoragePlace>>;
#[derive(Clone)]
struct ReturnFrame {
    end: LabelId,
    result: Option<Value>,
    array_bounds: Option<ArrayBounds>,
    array_density: Option<ArrayDensity>,
    int32: ReturnInt32,
}
/// Whether every `return` so far hands back an exact view of an Int32 cell, and the cell they all
/// copy it to, so the Double the call returns can remember it.
#[derive(Clone, Copy, PartialEq)]
enum ReturnInt32 {
    Unseen,
    Cell(SlotId),
    Lost,
}
#[derive(Clone, Copy)]
enum LValue {
    Slot(StoragePlace),
    ArrayElement(array::ArrayPlace),
    ObjectField(object::ObjectPlace),
    ObjectPresence(object::ObjectPlace),
    External(external::ExternalPlace),
    ErrorField {
        packet: SlotId,
        member: BuiltinMember,
    },
}
#[derive(Clone)]
enum Breakable {
    Loop { end: Destination, next: Destination },
    Switch { end: Destination },
}
#[derive(Clone)]
struct CallFrame {
    label: LabelId,
    arguments: Vec<Value>,
    argument_storage: Arc<[call_analysis::FrameArrayStorage]>,
    /// The Int32 cell each read-only Number parameter that every call passes as an exact Int32
    /// is also passed in: the callee builds its Int32 view from it, and the Double argument is
    /// left to whatever else reads it.
    int32_arguments: Vec<Option<SlotId>>,
    result: Option<Value>,
    receiver: Option<object::ObjectHandle>,
    return_address: SlotId,
    thrown: SlotId,
    exception_packet: completion::ExceptionPacket,
}
/// What the proof analysis and constant tracking know about slots and
/// expressions while a body is being emitted.
#[derive(Default, Clone)]
struct ProofState {
    known_numbers: HashMap<SlotId, u64>,
    enum_views: HashMap<SlotId, slot_views::EnumView>,
    finite_numbers: HashMap<SlotId, Vec<u64>>,
    safe_integer_numbers: HashSet<SlotId>,
    /// The operands of the host call being lowered that the range analysis proves are integers in
    /// `0..=i32::MAX`. A relative index among them needs no conversion and no lower clamp. It
    /// holds only for that call: a cell can hold another value afterwards.
    index_operands: HashSet<SlotId>,
    /// Unlike a known box, this says nothing about the selected kind or presence.
    frames: Vec<Arc<proof::Analysis>>,
    values: HashMap<SlotId, proof::Fact>,
}
/// The carrier a consumer reads the Number of an expression in. `Int32` is asked only where the
/// expression is an exact Int32 and the consumer reads that Int32 directly: a conditional then
/// merges its branches in an Int32 cell and a `Math` call keeps its Int32 result, instead of a
/// Double that is converted back.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NumberAs {
    Natural,
    Int32,
}

/// The call expansion in progress, the frames it has prepared and the contracts it collected.
#[derive(Default, Clone)]
struct CallState {
    calls: Vec<FunctionId>,
    implicit_calls: Option<HashSet<(hir::flow::UnitId, FunctionId)>>,
    returns: Vec<ReturnFrame>,
    invoked: HashSet<FunctionId>,
    contracts: HashMap<FunctionId, FrameContract>,
    /// The summarized callees a summary under construction met, and every summary already
    /// merged or referenced here, by address (the facts own them for the whole compilation).
    summary_callees: Vec<Arc<scalar_summaries::Summary>>,
    merged_summaries: HashSet<usize>,
    call_analysis: call_analysis::Cache,
    shared_validation: Option<call_analysis::SharedValidation>,
    frames: HashMap<FunctionId, CallFrame>,
    expansion: inlining::ExpansionState,
    /// The function whose region holds the code being emitted when a sliced callee is expanded
    /// inline: the suspension it contains belongs to that function, not to the callee.
    region_owner: Option<FunctionId>,
    /// The call expression a project call is being emitted for, from the expression that holds
    /// it to the call's invocation (`call_site`).
    site: Option<ExprId>,
    /// Set with `site` when the consumer of the call reads its Number as an exact Int32, so a
    /// `Math` call may keep the value as an Int32 (`NumberAs`).
    int32_demanded: bool,
    /// Set for a call whose result the statement discards, taken by the call before its
    /// operands are emitted.
    result_unused: bool,
    /// The argument ranges of the inlined calls being expanded, innermost last, with the function
    /// each belongs to (`site_ranges`).
    site_ranges: Vec<(FunctionId, HashMap<BindingId, integer_range::Range>)>,
    /// The argument ranges of the call being emitted, until its invocation takes them.
    pending_site_ranges: Option<(FunctionId, HashMap<BindingId, integer_range::Range>)>,
    tail_caller: Option<FunctionId>,
    tail_calls: Vec<tail_calls::Site>,
    frame_slots: HashMap<FunctionId, Vec<SlotId>>,
    /// The cells of each compiler frame stack, its depth first. The cells hold frames of calls that
    /// have returned once the depth is back where it began.
    frame_stacks: Vec<Vec<SlotId>>,
    /// Every cell the frame save and restore code allocated: its temporaries and literals. Their
    /// values follow the depth of the frame stacks, so they say nothing a caller can observe.
    frame_scratch: Vec<SlotId>,
    atomic_regions: Vec<(LabelId, LabelId)>,
}
/// A Map loop that is walking the key list: its key list and the slot of the position of the key
/// the body is on.
#[derive(Clone, Copy)]
struct LiveMapLoop {
    keys: SlotId,
    index: SlotId,
}
/// The lexical scopes, jump targets and exception routing of the body being emitted.
#[derive(Clone)]
struct ControlStack {
    scopes: Vec<Scope>,
    breakables: Vec<Breakable>,
    handlers: Vec<Destination>,
    finalizers: Vec<Finalizer>,
    exception_exit: Option<Destination>,
    pending_exception: completion::ExceptionPacket,
    caught_exceptions: HashMap<CatchId, completion::ExceptionPacket>,
    promise_rethrows: HashMap<BindingId, SlotId>,
    promise_return: Option<LabelId>,
    packet_scopes: Vec<completion::ExceptionPacket>,
    /// The Map loops being emitted, innermost last: a delete or clear in their body moves their
    /// position so the walk stays live. A callee is emitted with none: a loop whose callees can
    /// remove an entry is in `map_walks` instead.
    live_map_loops: Vec<LiveMapLoop>,
    /// The run-time records of the enclosing Map loops of this function whose callees can remove an
    /// entry, innermost last. Leaving such a loop unlinks its record.
    map_walks: Vec<SlotId>,
    /// The array parameters of the function whose body `block` is about to emit, whose length the
    /// body reads once before the first statement that loops or names them.
    deferred_lengths: Vec<(BindingId, Value)>,
}

impl ControlStack {
    /// The innermost scope that reserves `binding`, which is the current one unless a delayed
    /// setup declares a local of an enclosing block; else the current one, which lacks it.
    fn reserving_scope(&mut self, binding: BindingId) -> &mut Scope {
        let found = self
            .scopes
            .iter()
            .rposition(|scope| scope.contains_key(&binding));
        let index = found.unwrap_or(self.scopes.len() - 1);
        &mut self.scopes[index]
    }
}
/// The instructions, heap cells, labels and label addresses emitted so far.
#[derive(Default, Clone)]
struct CodeBuffer {
    heap: SharedHeap,
    routines: Vec<OutlinedRoutine>,
    code: Vec<Instruction>,
    extern_inputs: HashMap<String, usize>,
    labels: usize,
    relocations: Vec<instruction::LabelAddress>,
    /// Slots bound to the owning behaviour's component, which UASM spells as the `this` literal.
    owner_slots: HashSet<SlotId>,
    /// Labels the emitter created for a path that handles a value outside its required range.
    /// The late layout pass moves these blocks together after the main path.
    out_of_range_labels: HashSet<LabelId>,
    /// In the test mode of `claims`: the values with proven facts no enclosing expression has
    /// read yet, as the end of the code that left each, its cell and the facts.
    claims: Vec<claims::Waiting>,
}
/// Heap cells that a cloned emitter shares with the emitter it was cloned from until it
/// writes to one, so starting a root from a shared initialization costs nothing in its size.
#[derive(Default, Clone)]
struct SharedHeap {
    base: Arc<Vec<HeapSlot>>,
    tail: Vec<HeapSlot>,
}
impl SharedHeap {
    fn len(&self) -> usize {
        self.base.len() + self.tail.len()
    }
    fn iter(&self) -> impl Iterator<Item = &HeapSlot> {
        self.base.iter().chain(&self.tail)
    }
    fn push(&mut self, slot: HeapSlot) {
        self.tail.push(slot);
    }
    /// Later pushes stay private to each clone while the flattened cells are shared.
    fn share(&mut self) {
        if !self.tail.is_empty() {
            let mut cells = Arc::unwrap_or_clone(std::mem::take(&mut self.base));
            cells.append(&mut self.tail);
            self.base = Arc::new(cells);
        }
    }
    /// The cells as one slice; the pushes since the last `share` are folded into the shared part.
    fn as_slice(&mut self) -> &[HeapSlot] {
        self.share();
        &self.base
    }
    fn into_vec(self) -> Vec<HeapSlot> {
        let mut cells = Arc::unwrap_or_clone(self.base);
        cells.extend(self.tail);
        cells
    }
}
impl std::ops::Index<usize> for SharedHeap {
    type Output = HeapSlot;
    fn index(&self, index: usize) -> &HeapSlot {
        match index.checked_sub(self.base.len()) {
            Some(offset) => &self.tail[offset],
            None => &self.base[index],
        }
    }
}
impl std::ops::IndexMut<usize> for SharedHeap {
    fn index_mut(&mut self, index: usize) -> &mut HeapSlot {
        match index.checked_sub(self.base.len()) {
            Some(offset) => &mut self.tail[offset],
            None => &mut Arc::make_mut(&mut self.base)[index],
        }
    }
}
/// A body emitted once and reached by jumping to it with its operands copied into `slots`.
#[derive(Clone)]
struct OutlinedRoutine {
    element: ArrayElementKind,
    /// Whether the arrays it grows keep no presence cell.
    lean: bool,
    label: LabelId,
    return_address: SlotId,
    code: Vec<Instruction>,
    slots: [SlotId; 7],
}
/// What the instruction passes and the output read of the emitter once lowering is done. Why apart
/// from it: the emitter borrows the facts of the program, which are dropped before those start.
struct Listing<'o> {
    buffer: CodeBuffer,
    slots: SlotFacts,
    /// Unlike the completion packet, these exported cells have inspector values.
    serialized_fields: Vec<SlotId>,
    /// Only the frames and their cells.
    call: CallState,
    crossing: crossing::Crossing,
    extern_supported: Option<fn(&str) -> bool>,
    budget: &'o typeudon_hir::budget::CompilationBudget,
    diagnostics: &'o typeudon_hir::diagnostics::Diagnostics,
}

/// Synchronous call cycles can repeat work without a source loop. Only cycles
/// entirely inside atomic units can repeat without crossing a slicing boundary.
fn atomic_async_warning(
    facts: &ProgramFacts<'_>,
    sliced: bool,
    implicit: &HashSet<(hir::flow::UnitId, FunctionId)>,
) -> (Option<Warning>, Option<Box<BundleWork>>) {
    use typeudon_hir::flow::UnitKind;

    let index = &facts.index;
    let atomic = |unit| match index.unit(unit).kind {
        UnitKind::Function(id) => !facts.sliced_function(id, sliced),
        UnitKind::Handler { .. } => true,
        _ => false,
    };
    let live_atomic = |stmt, unit| {
        atomic(unit)
            && !facts.exceptions.unreachable_statement(stmt)
            && !facts.integer_ranges.unreachable(stmt)
    };
    let unreachable = |expr| facts.exceptions.unreachable_expression(expr);
    let (reachable, recursive) = index.async_work_units(atomic, unreachable, implicit);
    let loops: HashSet<_> = index
        .loop_units()
        .filter(|&(stmt, unit)| live_atomic(stmt, unit))
        .map(|(_, unit)| unit)
        .collect();
    let warning = atomic_work_warning(
        !loops.is_disjoint(&reachable),
        !recursive.is_disjoint(&reachable),
    );
    (
        warning,
        BundleWork::collect(facts, implicit, atomic, loops, reachable),
    )
}

pub fn atomic_work_warning(has_loop: bool, recursive: bool) -> Option<Warning> {
    let message = if has_loop {
        "An async job may reach a loop that runs without frame-slicing guards. \
         A synchronous callee or Promise reaction can run atomically, beyond the requested budget."
    } else if recursive {
        "An async job may reach recursive calls that run without frame-slicing guards, beyond the requested budget."
    } else {
        return None;
    };
    Some(Warning {
        code: "SLICING_ATOMIC_WORK".to_owned(),
        message: message.to_owned(),
    })
}

/// A listing as lowering leaves it, with what the later stages have to know of the lowering.
struct Lowered<'a, 'o> {
    listing: Listing<'o>,
    heap: Vec<HeapSlot>,
    entry_labels: Vec<(LabelId, &'a str)>,
    roots: HashSet<LabelId>,
    shared_returns: HashSet<SlotId>,
    async_regions: Vec<instruction::slicing::AsyncRegion>,
    async_slots: Option<instruction::slicing::AsyncBudget>,
    async_budget: Option<u32>,
    atomic_async_warning: Option<Warning>,
    bundle_work: Option<Box<BundleWork>>,
    guard_trace: Option<instruction::slicing::GuardTrace>,
    /// The bodies called outside every frame: the outlined routines and the shared initialization.
    called: Vec<frame_liveness::Routine>,
    implicit_printer: bool,
    number_helpers_called: bool,
}

/// What is known about individual heap slots: which hold private, transient, constant or converted values.
#[derive(Default, Clone)]
struct SlotFacts {
    /// The Int32 and UInt32 cells behind Doubles that were produced from them, valid within one statement.
    views: slot_views::DoubleViews,
    coalescible_results: HashSet<SlotId>,
    conditional_results: HashSet<SlotId>,
    // Private results of conditionals and native calls that nothing has consumed yet.
    fresh_results: HashSet<SlotId>,
    snapshot_slots: HashSet<SlotId>,
    exception_packet_temps: HashSet<SlotId>,
    error_object_temps: HashSet<SlotId>,
    /// Every slot allocated for an Error value, whichever place or copy it serves.
    error_values: HashSet<SlotId>,
    /// Every slot allocated for an Unknown value. It can hold an Error that a typed place handed
    /// over, which the slot's type does not say.
    unknown_values: HashSet<SlotId>,
    empty_strings: HashSet<SlotId>,
    known_singles: HashMap<SlotId, u32>,
    /// Int64, UInt32, UInt64, Byte and enum heap constants, as the fold registry's constants. Like
    /// the others, only a literal is recorded and a literal's cell is never written.
    known_wide: HashMap<SlotId, fold::Const>,
    /// String heap constants whose text is known, as UTF-16 code units. Only a literal is recorded, and
    /// a literal's cell is never written, so no write needs to forget it.
    known_strings: HashMap<SlotId, Arc<[u16]>>,
    /// Union values a never-rewritten local holds as the box of one scalar, by the local's cell:
    /// what the box holds is fixed where the local is declared (see `KnownBox`).
    known_boxes: HashMap<SlotId, mixed::KnownBox>,
    /// Cells of a union local whose every write holds a bounded Number arm
    /// (`Analysis::joined_number_arms`), and the copies of them.
    joined_number_arms: HashSet<SlotId>,
    /// Heap constants holding a `Vector3` made of known components, as component bits.
    known_vectors: HashMap<SlotId, [u32; 3]>,
    /// Vector3 heap constants a `const` already names: a second name copies instead of sharing
    /// the cell, as assignment of a value type does.
    named_vector_constants: HashSet<SlotId>,
    declared_local_slots: HashSet<SlotId>,
    /// Exact emitted local payload/tag pair initialized by a certified indexed read.
    saved_index_slots: HashMap<(SlotId, SlotId), (BindingId, ExprId)>,
    serialized_strings: HashSet<SlotId>,
    serialized_nullable_payloads: HashSet<SlotId>,
    stack_scratch: HashSet<SlotId>,
    /// The cells of `null_object`, which `copy` gives a destination as a null of its own type.
    null_objects: HashSet<SlotId>,
    /// The null cell of each type that `copy` has given a destination.
    typed_nulls: HashMap<SlotType, SlotId>,
    /// The physical zero-capacity backings, each with its persistent once-built flag.
    empty_array_backings: HashMap<SlotType, (SlotId, SlotId)>,
    /// The program's generator state for `Math.random()`, created by the first draw.
    random_state: Option<SlotId>,
}
/// Where fields, modules and the object under construction live.
#[derive(Default, Clone)]
struct StorageState {
    /// The four maps are written only while a template initializes, so a root cloned from it
    /// shares them instead of copying every entry.
    owner_reference_cookie: Option<SlotId>,
    persistent_objects: Arc<HashMap<FieldId, object::ObjectHandle>>,
    fixed_objects: Arc<HashMap<ShapeId, object::FixedObject>>,
    fields: Arc<HashMap<FieldId, StoragePlace>>,
    /// The Behaviour fields held in an Int32 cell, by the Double slot that stands for each.
    int32_fields: Arc<HashMap<SlotId, SlotId>>,
    modules: Arc<HashMap<BindingId, Option<StoragePlace>>>,
    object_receiver: Option<object::ObjectHandle>,
    /// `this` as a value while the store that hands the object under construction to a function
    /// value is emitted.
    held_receiver: Option<Value>,
    readiness: Option<object::Readiness>,
}
/// Why the current body is being emitted, which changes what it may assume or produce.
#[derive(Default, Clone)]
struct EmitMode {
    source_site: Option<hir::flow::Site>,
    unreachable: bool,
    validating: bool,
    initializing_storage: bool,
    ledger: deferral::Ledger,
    /// The next element read is the left operand of `??`, which consumes its absence.
    coalesced_read: bool,
    /// The array operand whose consumer wants an Int32 view of a found property.
    /// A nested read in the key need not pay for the outer read's conversion.
    int32_property_read: Option<ExprId>,
    /// The Int64 cell the text of the last element read or Int64 sum was built from, by the slot
    /// of the text. Why one pair and a check of the slot: a consumer asks right after the
    /// expression is emitted, and any other text slot has no cell to reuse.
    int64_loaded: Option<(SlotId, SlotId)>,
    /// The payload slot of the last Int32 array element read that may be absent, and the Int32 cell
    /// that holds it when present, for the `??` that consumes the read.
    int32_element: Option<(SlotId, SlotId)>,
    /// The payload slot of the last byte array element read and the Byte cell that holds it when
    /// present, for the `??` that consumes the read.
    byte_element: Option<(SlotId, SlotId, hir::TypedArrayKind)>,
    /// Each Double and the Byte cell of a `byte ?? constant` of the current statement: storing that
    /// Double into a byte array stores the cell, and an Int32 consumer widens the cell, without a
    /// round trip through the Double. Several operands of one expression (`a | (b << 8)`) each
    /// keep theirs.
    byte_copy: Vec<(SlotId, SlotId, hir::TypedArrayKind)>,
    collecting_contracts: bool,
    /// The body belongs to a function no entry reaches, so it never runs and no caller holds
    /// the arrays its parameters stand for.
    uncalled_root: bool,
    allowed_async_call: Option<FunctionId>,
    outlined: bool,
    /// The expression being evaluated is the operand of an index, `length` or for-of, the only
    /// places an external array field may be read.
    /// The conversion being emitted is a call to the Number printer that the analyses saw. Why not
    /// call the printer from any conversion: a call no analysis saw has no frame or call-graph edge.
    printer_site: bool,
    /// The printer is called where no call expression of the program calls it.
    implicit_printer: bool,
    /// The slot the last object field read loaded a typed array into, and the field's length cell
    /// (see `FixedObject::lengths`), when the field keeps one.
    loaded_typed_array_length: Option<(SlotId, (SlotId, SlotId))>,
}
#[derive(Clone)]
struct Emitter<'p> {
    buffer: CodeBuffer,
    proof: ProofState,
    control: ControlStack,
    call: CallState,
    program: &'p Program,
    optimize_number_inputs: bool,
    slicing: bool,
    extern_supported: Option<fn(&str) -> bool>,
    no_fold: bool,
    budget: &'p typeudon_hir::budget::CompilationBudget,
    diagnostics: &'p typeudon_hir::diagnostics::Diagnostics,
    facts: &'p ProgramFacts<'p>,
    methods: &'p HashMap<FunctionId, Function>,
    objects: &'p Objects,
    header_numbers: object::HeaderNumbers,
    /// Set when a module initializer can throw.
    module_failure: Option<module::ModuleFailure>,
    /// The head of the list of open Map walks whose callees can remove an entry.
    map_walk_head: Option<SlotId>,
    /// Some walk stays open across an `await`, so walks are not left in the order they opened.
    map_walks_interleave: bool,
    int32_counters: HashSet<BindingId>,
    /// Number comparisons lowered to a constant Boolean, with what decided the last lowering.
    decided_comparisons: HashMap<ExprId, DecidedBy>,
    /// The Int32 locals whose cell clamps at `i32::MAX` (`int32_saturating`).
    int32_saturating: HashSet<BindingId>,
    /// The Number locals held in a UInt32 cell (`uint32_locals`).
    uint32_locals: HashSet<BindingId>,
    /// The counters of Int32 counted loops only: they start non-negative and step up, which an
    /// Int32 local or parameter does not.
    loop_counters: HashSet<BindingId>,
    /// Immutable Number bindings whose Double slot is an exact view of this Int32 cell.
    int32_shadows: HashMap<BindingId, SlotId>,
    string_tests: HashMap<(BindingId, bool, String), ScalarValue>,
    /// Immutable Number bindings whose Double slot is an exact view of this UInt32 cell.
    uint32_shadows: HashMap<BindingId, SlotId>,
    /// The length an unassigned typed array parameter had at entry, by the slot holding the array:
    /// its Int32 cell and the Double view of it.
    typed_array_lengths: HashMap<SlotId, (SlotId, ScalarValue)>,
    /// The Int32 word each byte-read plan loaded at its anchor in the code being emitted.
    byte_word_values: HashMap<usize, integer::Int32Value>,
    /// The plain copies of the descriptor cells of an array held in a field of a fixed object, by the
    /// cell that holds the array and by every cell the backend copies it to.
    descriptor_shadows: HashMap<SlotId, array::DescriptorShadow>,
    /// Whether any store has gone past the end of an array, when a read asks
    /// (`array_layout::Analysis::hole_free_until_grown_at`).
    grown_cell: Option<SlotId>,
    /// Bigint locals held in Int64 cells (`int64_bigints`).
    int64_bigints: HashSet<BindingId>,
    /// Bigint parameters whose Int64 view, converted at entry, each use as an operand reads
    /// (`int64_parameter_shadow`).
    int64_shadows: HashMap<BindingId, SlotId>,
    slots: SlotFacts,
    storage: StorageState,
    mode: EmitMode,
    async_jobs: Option<async_jobs::AsyncJobs>,
    /// The job queue while `finish_async_jobs` holds `async_jobs`.
    draining_queue: Option<instruction::continuation_queue::QueueCells>,
    unobserved: Option<async_jobs::unobserved::Unobserved>,
    /// The type-audit sink, when this emission is the audit one: every natural reading is
    /// recorded into it for the parity check against the pre-emission semantic types.
    #[cfg(feature = "type-audit")]
    audit: Option<Arc<Mutex<TypeAuditData>>>,
}
/// The module and field initialization that several entries share.
struct SharedInit {
    code: Vec<Instruction>,
    label: LabelId,
    return_address: SlotId,
}
pub use helper_links::unlink_unreached as unlink_unreached_helpers;

/// Give each exported method that would gain from Int32 parameters a guarded private copy (see
/// `typeudon_hir_passes::split_entries`).
pub fn split_open_entries(
    program: &mut Program,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> Result<()> {
    let splits = typeudon_analysis::int32_parameters::entry_splits(program);
    typeudon_hir_passes::split_entries::split(program, &splits, |program, copies| {
        typeudon_analysis::integer_ranges::entry_windows(program, copies, budget)
    })
}

// Thread-local, like the existing expansion counters: tests run the pipeline on their own thread.
#[cfg(feature = "expansion-counter")]
thread_local! {
    static PREPARES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static EMIT_ATTEMPTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(feature = "expansion-counter")]
pub fn reset_emit_counts() {
    PREPARES.with(|count| count.set(0));
    EMIT_ATTEMPTS.with(|count| count.set(0));
}

#[cfg(feature = "expansion-counter")]
pub fn emit_counts() -> (usize, usize) {
    (
        PREPARES.with(|count| count.get()),
        EMIT_ATTEMPTS.with(|count| count.get()),
    )
}

pub use expr_types::{ExprTypeFact, SemanticTypes};
pub use place_facts::{
    PlaceFact, PlaceFacts, PlaceMutability, PlaceReceiver, PlaceStorageKind, PlaceWrite,
};

/// What a type audit collects, behind a lock the emitter templates share: the semantic types
/// established before emission, and the type of every expression the final outlined
/// emission evaluated in its natural reading. Only the audit entry point fills it.
#[cfg(feature = "type-audit")]
#[derive(Default)]
struct TypeAuditData {
    semantic: Option<SemanticTypes>,
    observed: HashMap<ExprId, Vec<ValueType>>,
    places: Option<PlaceFacts>,
    observed_places: HashMap<ExprId, Vec<ObservedPlace>>,
    store_facts: Option<StoreFacts>,
}

/// One object place decision the emitter made, visit by visit: the mutability and payload
/// type its projection answered.
#[cfg(feature = "type-audit")]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ObservedPlace {
    pub mutable: bool,
    pub ty: ValueType,
}

/// The result of a type audit emission: the pre-emission semantic types beside the types the
/// emitter actually held, visit by visit, for the differential parity check.
#[cfg(feature = "type-audit")]
pub struct TypeAudit {
    pub semantic: SemanticTypes,
    pub observed: HashMap<ExprId, Vec<ValueType>>,
    /// The typed place facts established before emission, beside the object places the
    /// emitter actually projected.
    pub places: PlaceFacts,
    pub observed_places: HashMap<ExprId, Vec<ObservedPlace>>,
    /// The pre-emission store adaptation/fit facts.
    pub store_facts: StoreFacts,
}

#[cfg(feature = "type-audit")]
type AuditArg = Option<Arc<Mutex<TypeAuditData>>>;
#[cfg(not(feature = "type-audit"))]
type AuditArg = Option<()>;

/// Emit with a type audit: the artifact, and the semantic types established before emission
/// beside every type the final outlined emission held for an expression in its natural
/// reading.
#[cfg(feature = "type-audit")]
pub fn emit_with_type_audit(
    program: &Program,
    options: &EmitOptions,
) -> Result<(Artifact, TypeAudit)> {
    emit_with_type_audit_at_sites(program, options, true)
}

/// Audit the ordinary emission with the same source-map request as the file driver.
#[doc(hidden)]
#[cfg(feature = "type-audit")]
pub fn emit_with_type_audit_at_sites(
    program: &Program,
    options: &EmitOptions,
    extern_sites: bool,
) -> Result<(Artifact, TypeAudit)> {
    emit_requested_audit(program, options, extern_sites, TypeAuditData::default())
}

#[cfg(feature = "type-audit")]
fn emit_requested_audit(
    program: &Program,
    options: &EmitOptions,
    extern_sites: bool,
    data: TypeAuditData,
) -> Result<(Artifact, TypeAudit)> {
    let data = Arc::new(Mutex::new(data));
    let audit = Some(Arc::clone(&data));
    let artifact = emit_with_diagnostics(
        program,
        options,
        EmitScope::ordinary(extern_sites),
        &audit,
        None,
    )?;
    let mut guard = data.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let semantic = guard
        .semantic
        .take()
        .expect("a type audit carries the semantic types built before emission");
    let observed = std::mem::take(&mut guard.observed);
    let places = guard
        .places
        .take()
        .expect("a type audit carries the place facts built before emission");
    let observed_places = std::mem::take(&mut guard.observed_places);
    let store_facts = guard
        .store_facts
        .take()
        .expect("a type audit carries the store facts built before emission");
    Ok((
        artifact,
        TypeAudit {
            semantic,
            observed,
            places,
            observed_places,
            store_facts,
        },
    ))
}

pub fn emit(program: &Program, options: &EmitOptions) -> Result<Artifact> {
    emit_with_extern_sites(program, options, true)
}

/// Emit the same program, collecting the address-to-origin table only when requested.
pub fn emit_with_extern_sites(
    program: &Program,
    options: &EmitOptions,
    extern_sites: bool,
) -> Result<Artifact> {
    emit_with_slice_trace(program, options, extern_sites, None)
}

/// Diagnostic-only entry for the existing file driver's explanation request. No trace is part of
/// an Artifact, and an unsuccessful emission cannot publish a report for a different program.
#[doc(hidden)]
pub fn emit_with_slice_trace(
    program: &Program,
    options: &EmitOptions,
    extern_sites: bool,
    trace: Option<&mut SliceTraceReport>,
) -> Result<Artifact> {
    emit_with_diagnostics(
        program,
        options,
        EmitScope::ordinary(extern_sites),
        &None,
        trace,
    )
}

/// Provisional batch emission. The file driver must close the provider graph
/// before publishing the returned artifact.
#[doc(hidden)]
pub fn emit_batch_with_slice_trace(
    program: &Program,
    options: &EmitOptions,
    extern_sites: bool,
    trace: Option<&mut SliceTraceReport>,
) -> Result<Artifact> {
    emit_with_diagnostics(
        program,
        options,
        EmitScope {
            extern_sites,
            result_contracts: true,
        },
        &None,
        trace,
    )
}

#[derive(Clone, Copy)]
struct EmitScope {
    extern_sites: bool,
    result_contracts: bool,
}
impl EmitScope {
    fn ordinary(extern_sites: bool) -> Self {
        Self {
            extern_sites,
            result_contracts: false,
        }
    }
}

fn emit_with_diagnostics(
    program: &Program,
    options: &EmitOptions,
    scope: EmitScope,
    audit: &AuditArg,
    mut trace: Option<&mut SliceTraceReport>,
) -> Result<Artifact> {
    attempts(program, options, audit, &mut |solved| {
        emit_program(solved, scope, audit, trace.as_deref_mut())
    })
}

/// Judges a program and emits nothing. Every refusal of the source is raised here. What emission
/// alone can still refuse is about the emitted code: an extern the target does not implement, a
/// budget, or a broken invariant.
/// Answers what the program's behaviour calls require of the other side. `batch_result_contracts`
/// is whether the caller closes the provider graph, as for `emit_batch_with_slice_trace`.
pub fn admit(
    program: &Program,
    options: &EmitOptions,
    batch_result_contracts: bool,
) -> Result<WireContracts> {
    attempts(program, options, &None, &mut |attempt| {
        let SolvedProgram {
            program,
            options,
            solved,
            mut clock,
            kept: _,
        } = attempt;
        let analysed = analyze_program(
            program,
            options,
            solved,
            &mut clock,
            &None,
            batch_result_contracts,
        )?;
        admit_program(program, &analysed, options)?;
        Ok(WireContracts::new(program, &analysed.facts))
    })
}

/// A program with the range solve of one attempt at it.
struct SolvedProgram<'p, 'o> {
    program: &'p Program,
    options: &'p EmitOptions<'o>,
    solved: facts::Solved,
    clock: std::time::Instant,
    /// What the solve keeps for a later attempt, and whether one may follow.
    kept: Option<(&'p mut facts::Kept, bool)>,
}

/// Runs `finish` on the program, again where another range search or the general Number printer
/// may answer its refusal.
fn attempts<'o, T>(
    program: &Program,
    options: &EmitOptions<'o>,
    audit: &AuditArg,
    finish: &mut dyn FnMut(SolvedProgram<'_, 'o>) -> Result<T>,
) -> Result<T> {
    // Density and element presence must see the same element kinds as emission, even
    // when optimization is disabled or the range solve is retried.
    let nullable = analysis::array_layout::element_retype::nullable_storage(program);
    let program = nullable.as_ref().unwrap_or(program);
    // Why decided here when the source says so: the retry below repeats the whole emission.
    let general;
    let program = if !program.implicit_number_text
        && program.number_text.is_some()
        && hir::caught_text::converts_caught_value(program)
    {
        general = Program {
            implicit_number_text: true,
            ..program.clone()
        };
        &general
    } else {
        program
    };
    // Why a loop of attempts: a loop searched without relations may leave an access unproved
    // that the emission refuses, and searching every loop may prove it.
    let mut retry = range_retry::Retry::new(options.relation_effort);
    let mut kept = facts::Kept::default();
    let mut range_trace = range_retry::Trace::start();
    loop {
        let attempt = EmitOptions {
            relation_effort: Some(retry.effort()),
            ..*options
        };
        let mut observed = range_retry::Attempt {
            trace: range_trace,
            narrowed: false,
        };
        let result = with_printer(program, &attempt, audit, &mut kept, &mut observed, finish);
        if result.is_ok() {
            return result;
        }
        let again = retry.after_refusal(observed.narrowed);
        if let Some(trace) = &mut range_trace {
            trace.note_retry(again);
        }
        if !again {
            return result;
        }
    }
}

fn with_printer<'o, T>(
    program: &Program,
    options: &EmitOptions<'o>,
    audit: &AuditArg,
    kept: &mut facts::Kept,
    observed: &mut range_retry::Attempt,
    finish: &mut dyn FnMut(SolvedProgram<'_, 'o>) -> Result<T>,
) -> Result<T> {
    #[cfg(not(feature = "type-audit"))]
    let _ = audit;
    match solve(program, options, Some(kept), observed, finish) {
        // Why a second attempt and not an answer decided beforehand: the calls the backend makes
        // to the printer without a call expression follow from the bodies as they are emitted, and
        // a program that makes none keeps the printer specialised to its written calls.
        Err(error) if error.root_cause().is::<ImplicitPrinter>() => {
            // The attempt may have been emitted before it was dropped. Do not compare its
            // observations with the facts of the general-printer attempt that will become output.
            #[cfg(feature = "type-audit")]
            if let Some(audit) = audit {
                let mut audit = audit
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                *audit = TypeAuditData::default();
            }
            let mut general = program.clone();
            general.implicit_number_text = true;
            // Why nothing kept here: the walks kept are those of `program`, not of this copy.
            observed.trace = observed.trace.map(range_retry::Trace::printer_replacement);
            solve(&general, options, None, observed, finish)
        }
        result => result,
    }
}

/// An emission called the Number printer where the analysis had assumed no such call.
#[derive(Debug)]
struct ImplicitPrinter;
impl std::fmt::Display for ImplicitPrinter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the Number printer is called without a call expression")
    }
}
impl std::error::Error for ImplicitPrinter {}

fn solve<'o, T>(
    program: &Program,
    options: &EmitOptions<'o>,
    mut kept: Option<&mut facts::Kept>,
    observed: &mut range_retry::Attempt,
    finish: &mut dyn FnMut(SolvedProgram<'_, 'o>) -> Result<T>,
) -> Result<T> {
    #[cfg(feature = "expansion-counter")]
    PREPARES.with(|count| count.set(count.get() + 1));
    let mut clock = std::time::Instant::now();
    let effort = options.relation_effort.unwrap_or_default();
    let solved = facts::Solved::new(
        program,
        options.diagnostics,
        options.budget,
        &effort,
        kept.as_deref_mut(),
        &mut observed.narrowed,
    );
    lap("pre-analysis/solve", &mut clock, options.budget);
    // The program the last rewrite made, if any did. Why one and not one per rewrite: each
    // replaces the one before it, and a program is large.
    let mut rewritten = None;
    // Why not under a slice budget: the Int32 backing pays its conversions at the boundaries of
    // sliced callees that a Double array does not (1,145,266 against 1,102,066 instructions on a
    // generated 300-callee program), so the retyping is a loss there.
    let retyped = (options.optimize && options.slice_budget.is_none())
        .then(|| solved.retyped(rewritten.as_ref().unwrap_or(program)))
        .flatten();
    if retyped.is_some() {
        rewritten = retyped;
    }
    lap("pre-analysis/retype", &mut clock, options.budget);
    // Why widened also under a slice budget: it retypes only a local nothing but its indexing and
    // length reach, so no call, field or closure can see the backing; a snapshot keeps the
    // reference slot as it keeps any local's, and a yield writes nothing to the backing.
    let widened = options
        .optimize
        .then(|| analysis::wide_typed_arrays::retyped(rewritten.as_ref().unwrap_or(program)))
        .flatten();
    if widened.is_some() {
        rewritten = widened;
    }
    let program = rewritten.as_ref().unwrap_or(program);
    lap("pre-analysis/widen", &mut clock, options.budget);
    // Why shared programs go without flags too: an array that crosses a behaviour boundary is
    // Sparse by contract, so only the arrays proved Dense lose their flags, and a site that
    // cannot tell reads the presence cell at run time or refuses.
    solved.record_census(options.diagnostics);
    // The solves are done, so whether a refusal from here on gets another effort is settled.
    let retry_may_follow = range_retry::may_follow(&effort, observed.narrowed);
    let result = finish(SolvedProgram {
        program,
        options,
        solved,
        clock,
        kept: kept.map(|kept| (kept, retry_may_follow)),
    });
    if let Some(trace) = observed.trace {
        trace.note_pass(program.implicit_number_text, &result);
    }
    result
}

/// The program the instruction passes see, with the cells the host names.
fn unit<'a>(
    e: &'a mut Listing,
    heap: &'a mut Vec<HeapSlot>,
    exported: &'a HashSet<&'a str>,
    entries: &'a [LabelId],
) -> instruction::facts::Unit<'a> {
    instruction::facts::Unit::new(
        &mut e.buffer.code,
        heap,
        exported,
        &e.buffer.extern_inputs,
        &e.buffer.relocations,
        entries,
        &mut e.buffer.labels,
    )
}

/// When the instruction passes run relative to the cut of a program into slices.
#[derive(Clone, Copy)]
enum Stage<'a> {
    /// The program is not sliced.
    Whole,
    /// Before the cut (`sliced_passes`). The passes that place blocks or change how a call
    /// returns wait for `AfterSlicing`: the cut finds a sliced function, its calls and its
    /// suspensions by where the code lies and by the form of its jumps.
    BeforeSlicing(&'a sliced_passes::Uncut),
    /// After the cut: the guards and resume entries are control flow the passes that reason
    /// about whole-program reads cannot see, so those are skipped.
    AfterSlicing,
}

/// Removes jumps to the next instruction and branches that only skip a single jump. Returns
/// whether an instruction was removed.
fn simplify_jumps(
    e: &mut Listing,
    heap: &mut Vec<HeapSlot>,
    exported: &HashSet<&str>,
    entries: &[LabelId],
) -> bool {
    let before = e.buffer.code.len();
    instruction::eliminate_fallthrough_jumps(&mut e.buffer.code);
    let supported = e.extern_supported;
    instruction::branch_inversion::retarget(&mut unit(e, heap, exported, entries), supported);
    instruction::eliminate_fallthrough_jumps(&mut e.buffer.code);
    e.buffer.code.len() != before
}

/// Instruction-level passes over the finished program.
fn optimize_instructions(
    e: &mut Listing,
    program: &Program,
    stage: Stage,
    heap: &mut Vec<HeapSlot>,
    entry_labels: &[(LabelId, &str)],
    shared_returns: &HashSet<SlotId>,
    roots: &HashSet<LabelId>,
) {
    let entries = entry_labels
        .iter()
        .map(|(label, _)| *label)
        .collect::<Vec<_>>();
    let sliced = matches!(stage, Stage::AfterSlicing);
    let uncut = match stage {
        Stage::BeforeSlicing(uncut) => Some(uncut),
        _ => None,
    };
    let thread = |code: &mut [Instruction]| match uncut {
        Some(uncut) => instruction::jumps::thread_within(code, &uncut.zones(code), &uncut.pinned),
        None => instruction::jumps::thread(code),
    };
    let mut exported = serialized_names(program);
    exported.extend(
        uncut
            .iter()
            .flat_map(|uncut| &uncut.symbols)
            .map(String::as_str),
    );
    // Why the size: below it the passes follow the calls that resolve, which a segment cannot.
    // Why not before the cut: the segment phases hold the passes that place blocks.
    let segmented = !sliced && uncut.is_none() && e.buffer.code.len() >= segment_passes::MINIMUM;
    if segmented {
        segment_passes::run_phase(e, heap, &exported, roots, None, segment_passes::early_view);
    } else {
        if !sliced {
            // Unused conversions would otherwise keep the snapshots they read alive.
            instruction::unread_stores::eliminate(&mut e.buffer.code, &*heap, &exported);
        }
        instruction::copies::eliminate_snapshots(
            &mut e.buffer.code,
            &e.slots.snapshot_slots,
            &e.buffer.extern_inputs,
        );
        let private_copies = e
            .slots
            .snapshot_slots
            .union(&e.slots.declared_local_slots)
            .copied()
            .collect();
        instruction::copies::eliminate_multiple_reads(
            &mut e.buffer.code,
            &*heap,
            &private_copies,
            &e.buffer.extern_inputs,
        );
        if !sliced {
            instruction::copies::eliminate_branch_snapshots(
                &mut e.buffer.code,
                &*heap,
                &private_copies,
                &e.buffer.extern_inputs,
                &e.buffer.relocations,
                &entries,
            );
        }
        instruction::result_coalesce::coalesce(&mut e.buffer.code, &*heap, &e.buffer.relocations);
    }
    if segmented {
        segment_passes::run_phase(
            e,
            heap,
            &exported,
            roots,
            None,
            segment_passes::decided_view,
        );
    } else {
        instruction::conditional_copies::coalesce(
            &mut e.buffer.code,
            &*heap,
            &e.slots.conditional_results,
            &e.buffer.relocations,
            &entries,
        );
        if !sliced {
            instruction::unread_stores::eliminate(&mut e.buffer.code, &*heap, &exported);
        }
        if !sliced {
            instruction::facts::rules::branch_on_constant(&mut unit(e, heap, &exported, &[]));
        }
        if !sliced {
            instruction::facts::orderings::implied(&mut unit(e, heap, &exported, &entries));
            // Why not before the cut: it puts the blocks it makes at the end of the program.
            if uncut.is_none() {
                instruction::known_branches::thread(&mut unit(e, heap, &exported, &entries));
            }
        }
    }
    thread(&mut e.buffer.code);
    let frame_returns = e
        .call
        .frames
        .values()
        .map(|frame| frame.return_address)
        .chain(shared_returns.iter().copied())
        .collect();
    instruction::jumps::eliminate_unaddressed_tails(
        &mut e.buffer.code,
        &mut e.buffer.relocations,
        &entries,
        &frame_returns,
    );
    if !sliced {
        // Not only before threading: the joins it leaves unreachable were the only readers of
        // the copies that fed them.
        instruction::unread_stores::eliminate(&mut e.buffer.code, &*heap, &exported);
        instruction::jumps::straighten(
            &mut e.buffer.code,
            &e.buffer.relocations,
            &entries,
            uncut.map_or(&HashSet::default(), |uncut| &uncut.pinned),
        );
        // The tests that decided are gone now: a snapshot read once after a step of its cell
        // no longer has a test between the step and the read.
        if segmented {
            segment_passes::run_phase(e, heap, &exported, roots, None, segment_passes::placed_view);
        } else {
            instruction::copies::eliminate_snapshots(
                &mut e.buffer.code,
                &e.slots.snapshot_slots,
                &e.buffer.extern_inputs,
            );
            {
                let mut unit = unit(e, heap, &exported, &entries);
                instruction::object_array_forward::forward(&mut unit);
                instruction::scalar_arrays::replace(&mut unit);
                // After placement: the copies of a chain are then on one run.
                instruction::forward_copies::forward(&mut unit);
            }
            instruction::unread_stores::eliminate(&mut e.buffer.code, &*heap, &exported);
        }
    }
    if uncut.is_none() {
        instruction::cold_blocks::place_out_of_range_blocks(
            &mut e.buffer.code,
            &e.buffer.relocations,
            &entries,
            &e.buffer.out_of_range_labels,
        );
        instruction::cold_blocks::place_terminal_blocks(
            &mut e.buffer.code,
            &e.buffer.relocations,
            &entries,
        );
    }
    instruction::eliminate_fallthrough_jumps(&mut e.buffer.code);
    let return_addresses = e
        .call
        .frames
        .values()
        .map(|frame| frame.return_address)
        .collect();
    if uncut.is_none() {
        instruction::return_addresses::initialize_single_call(
            &mut e.buffer.code,
            &mut e.buffer.relocations,
            &return_addresses,
        );
        // Before the loop passes: a return through a constant cell is a plain jump, so the point
        // it returns to is not an extra entry of the loop around it.
        instruction::return_addresses::direct_single_returns(
            &mut e.buffer.code,
            &mut e.buffer.relocations,
            &e.buffer.extern_inputs,
        );
    }
    if !sliced {
        forward_and_share(
            e,
            heap,
            uncut,
            &exported,
            &entries,
            shared_returns,
            &return_addresses,
            roots,
        );
    }
    // Why a second time: forwarding and sharing leave the copy of an inlined result on its
    // predecessor's own edge, where the earlier run saw the test behind a shared join. Why only
    // retargeting here: copying a join's code this late makes some programs larger
    // and slower.
    if !sliced && uncut.is_none() {
        instruction::known_branches::retarget(&mut unit(e, heap, &exported, &entries));
        thread(&mut e.buffer.code);
    }
    // Why not before the cut: it appends the blocks it makes to the program.
    if !sliced && uncut.is_none() {
        instruction::loop_recurrences::run(&mut unit(e, heap, &exported, &entries));
    }
    // The passes after the first threading can leave a branch aimed at a jump.
    thread(&mut e.buffer.code);
    instruction::jumps::eliminate_unaddressed_tails(
        &mut e.buffer.code,
        &mut e.buffer.relocations,
        &entries,
        &frame_returns,
    );
    if simplify_jumps(e, heap, &exported, &entries) {
        instruction::jumps::eliminate_unaddressed_tails(
            &mut e.buffer.code,
            &mut e.buffer.relocations,
            &entries,
            &frame_returns,
        );
    }
}

fn share_and_prune_cells(
    e: &mut Listing,
    heap: &[HeapSlot],
    serialized: &HashSet<&str>,
    optimize: bool,
) -> HashSet<SlotId> {
    let mut merged = instruction::merge_constants::merge_constants(
        &mut e.buffer.code,
        heap,
        serialized,
        &e.buffer.relocations,
        &e.buffer.extern_inputs,
    );
    if optimize {
        merged.extend(instruction::share_temporaries::share_temporaries(
            &mut e.buffer.code,
            heap,
            &e.buffer.relocations,
            &e.buffer.extern_inputs,
        ));
    }
    merged.extend(instruction::dead_cells::unreferenced(
        &e.buffer.code,
        heap,
        serialized,
    ));
    merged
}

/// Why the last instruction pass: any later rewrite into `COPY` of the reads that fill the boxes
/// would retype them.
fn share_boxes(
    e: &mut Listing,
    heap: &mut Vec<HeapSlot>,
    options: &EmitOptions,
    serialized: &HashSet<&str>,
    entry_labels: &mut [(LabelId, &str)],
) -> instruction::box_constants::Boxes {
    if !options.optimize {
        return Default::default();
    }
    instruction::box_constants::share(
        &mut e.buffer.code,
        heap,
        &mut e.buffer.relocations,
        &mut e.buffer.labels,
        &e.buffer.extern_inputs,
        serialized,
        entry_labels,
    )
}

// A constructor may return to a field store before returning to its caller.
// The first placement cannot move a return point while a cell holds its
// address. Direct returns can leave it with one ordinary predecessor.
fn place_direct_returns(e: &mut Listing, entry_labels: &[(LabelId, &str)]) {
    // A call that still stores a continuation needs its jump. The fold VM
    // uses that jump to follow the callee and prove which slots it overwrites
    // before reading. Fallthrough can force a replay of the entire frame.
    // A relocation can still name a discarded slot. The instruction
    // stream tells us whether any indirect return actually survives.
    if e.buffer
        .code
        .iter()
        .any(|op| matches!(op, Instruction::JumpIndirect(_)))
    {
        return;
    }
    let entries = entry_labels
        .iter()
        .map(|(label, _)| *label)
        .collect::<Vec<_>>();
    instruction::jumps::straighten(
        &mut e.buffer.code,
        &e.buffer.relocations,
        &entries,
        &HashSet::default(),
    );
    instruction::eliminate_fallthrough_jumps(&mut e.buffer.code);
}

/// The passes that read the single-call return addresses as constants, forward copies across
/// calls and share cells; they run on a whole program or on the part before the cut.
#[allow(clippy::too_many_arguments)]
fn forward_and_share(
    e: &mut Listing,
    heap: &mut Vec<HeapSlot>,
    uncut: Option<&sliced_passes::Uncut>,
    exported: &HashSet<&str>,
    entries: &[LabelId],
    shared_returns: &HashSet<SlotId>,
    return_addresses: &HashSet<SlotId>,
    roots: &HashSet<LabelId>,
) {
    let indirect_returns = return_addresses
        .iter()
        .chain(shared_returns)
        .copied()
        .collect();
    let budget = e.budget;
    instruction::loop_bound::reuse(
        &mut e.buffer.code,
        &*heap,
        &e.slots.coalescible_results,
        exported,
        &e.buffer.extern_inputs,
        (&e.buffer.relocations, entries, &indirect_returns),
        &mut e.buffer.labels,
    );
    // The single-call return addresses are constants only now, so a forwarded one can be
    // read directly, and the cells that remain copies of one another can share a cell.
    // Why also below the size: the forwarding passes keep facts across a call only where
    // `link_calls` resolves it. Code that resolves none loses nothing by the cut, and a
    // segment holds what its callees do where the calls resolve (`instruction::summarize`).
    // Why only the size test below the threshold: the summaries are not used there, and they
    // cost a pass over the program.
    let mut clock = std::time::Instant::now();
    let calls = if e.buffer.code.len() >= segment_passes::MINIMUM_WITH_SUMMARIES {
        instruction::summarize(
            &e.buffer.code,
            heap.len(),
            &e.buffer.relocations,
            roots,
            entries,
            &e.buffer.extern_inputs,
        )
    } else {
        instruction::Calls {
            resolves: instruction::resolves_calls(&e.buffer.code, &e.buffer.relocations, entries),
            summaries: None,
        }
    };
    lap("optimize/summarize", &mut clock, budget);
    let forwarding_segmented = e.buffer.code.len() >= segment_passes::MINIMUM
        || !calls.resolves
        || (calls.summaries.is_some()
            && e.buffer.code.len() >= segment_passes::MINIMUM_WITH_SUMMARIES);
    // Inlining and forwarding have by now put the two subtractions of a difference and its
    // own difference on one path.
    if forwarding_segmented {
        // Why two calls: the phase is named after the function's type, which one function
        // pointer over both would lose.
        if uncut.is_none() {
            segment_passes::run_phase(
                e,
                heap,
                exported,
                roots,
                calls.summaries.as_ref(),
                segment_passes::forwarding_view::<true>,
            );
        } else {
            segment_passes::run_phase(
                e,
                heap,
                exported,
                roots,
                calls.summaries.as_ref(),
                segment_passes::forwarding_view::<false>,
            );
        }
    } else {
        let diagnostics = e.diagnostics;
        segment_passes::forwarding(
            &mut unit(e, heap, exported, entries),
            diagnostics,
            uncut.is_none(),
        );
    }
    if uncut.is_none() {
        instruction::return_addresses::direct_single_returns(
            &mut e.buffer.code,
            &mut e.buffer.relocations,
            &e.buffer.extern_inputs,
        );
    }
    instruction::eliminate_fallthrough_jumps(&mut e.buffer.code);
    if uncut.is_none() && e.buffer.code.len() >= segment_passes::MINIMUM {
        segment_passes::run_phase(e, heap, exported, roots, None, segment_passes::sharing_view);
    } else {
        let mut unshared = exported.clone();
        unshared.extend(
            uncut
                .iter()
                .flat_map(|uncut| &uncut.unshared)
                .map(String::as_str),
        );
        instruction::coalesce_cells::coalesce(&mut unit(e, heap, &unshared, entries), budget);
        instruction::unread_stores::eliminate_overwritten(&mut instruction::facts::Unit::new(
            &mut e.buffer.code,
            heap,
            exported,
            &e.buffer.extern_inputs,
            &e.buffer.relocations,
            entries,
            &mut e.buffer.labels,
        ));
        let extern_supported = e.extern_supported;
        instruction::branch_inversion::invert(
            &mut unit(e, heap, exported, entries),
            extern_supported,
        );
    }
    // Last, so that it only deletes: see `hoist_array_loads/unguard.rs`.
    instruction::hoist_array_loads::drop_marked_tests(&mut e.buffer.code);
}

/// The heap symbols the host reads or writes by name; no pass may drop or rename them.
pub(crate) fn serialized_names(program: &Program) -> HashSet<&str> {
    program
        .fields
        .iter()
        .filter_map(|f| f.serialized_name.as_deref())
        .chain(entry_completion::EXPORTS.iter().copied())
        .collect()
}

/// What the analyses find out before a program is judged.
struct Analysed<'p> {
    /// The whole-program facts every later stage reads.
    facts: ProgramFacts<'p>,
    /// The slice budget when the program is compiled for async slicing (it has an async function
    /// and the caller asked for a budget).
    async_budget: Option<u32>,
    /// The program schedules async work across behaviours.
    shared_async: bool,
}

fn analyze_program<'p>(
    program: &'p Program,
    options: &EmitOptions,
    solved: facts::Solved,
    started: &mut std::time::Instant,
    audit: &AuditArg,
    result_contracts: bool,
) -> Result<Analysed<'p>> {
    let shared_async = admission::request(program, options)?;
    // Why one index for the whole run: the analyses read the same program and each used to derive
    // its own mentions and call edges with a walk.
    let mut clock = std::time::Instant::now();
    let index = typeudon_hir::flow::Index::build(program);
    lap("index", &mut clock, options.budget);
    let mut await_facts = async_await::analyze(program, &index)?;
    let async_budget = options
        .slice_budget
        .filter(|_| program.functions.values().any(|function| function.is_async));
    if async_budget.is_some() {
        await_facts.tail.clear();
        await_facts.suspend.extend(
            program
                .functions
                .values()
                .filter(|function| {
                    function.is_async || program.sliced_callees.contains(&function.id)
                })
                .map(|function| function.id),
        );
    }
    await_facts.child_calls |= !program.sliced_callees.is_empty();
    let (mut facts, async_answer) = ProgramFacts::build(
        index,
        await_facts,
        solved,
        options.diagnostics,
        async_budget.is_some(),
        options.budget,
        audit,
        result_contracts,
    )?;
    if !options.optimize {
        // Why none: an unoptimized build keeps every call, and a callee needs its frame then.
        facts.inlined_sliced.clear();
    }
    if let Some(answer) = async_answer {
        admission::async_budget(program, &mut facts, &answer)?;
    }
    lap("analyze", started, options.budget);
    Ok(Analysed {
        facts,
        async_budget,
        shared_async,
    })
}

/// A JSON string literal for UTF-16 code units. `serde_json` takes a `str`, which cannot hold a
/// lone surrogate, so every unit outside printable ASCII is written as a `\uXXXX` escape.
fn ascii_json_string(units: &[u16]) -> String {
    let mut text = String::from("\"");
    for &unit in units {
        match unit {
            0x22 => text.push_str("\\\""),
            0x5C => text.push_str("\\\\"),
            0x20..=0x7E => text.push(char::from(unit as u8)),
            _ => text.push_str(&format!("\\u{unit:04X}")),
        }
    }
    text.push('"');
    text
}

/// The exported string variable in which the Unity importer records the children it created.
const OWNED_CHILDREN_RECORD: &str = "__tasm_owned_children";

fn render_artifact(
    program: &Program,
    e: &Listing<'_>,
    heap: &[HeapSlot],
    entry_labels: &instruction::ExportLabels<'_>,
) -> (Artifact, listing::Layout) {
    let mut directives = Vec::new();
    for name in entry_completion::EXPORTS {
        directives.push(listing::Directive::Export(name.to_string()));
    }
    let mut children = Vec::new();
    let mut owner: Option<OwnerField> = None;
    let mut string_choices = Vec::new();
    let mut references = Vec::new();
    for field in &program.fields {
        if let Some(name) = &field.serialized_name {
            references.extend(field.references.iter().map(|type_id| BehaviourReference {
                field: name.clone(),
                type_id: type_id.clone(),
            }));
        }
        if let (Some(name), Some(values)) = (&field.serialized_name, &field.string_choices) {
            string_choices.push(StringChoices {
                field: name.clone(),
                values: values.clone(),
            });
        }
        if let (Some(name), Some(class)) = (&field.serialized_name, &field.sub_behaviour) {
            children.push(SubBehaviour {
                field: name.clone(),
                class: class.name.clone(),
                type_id_prefix: class.type_id_prefix.clone(),
            });
        }
        if let (Some(name), Some(class)) = (&field.serialized_name, &field.owner) {
            // The frontend refuses a second one.
            owner = Some(OwnerField {
                field: name.clone(),
                type_id: class.clone(),
            });
        }
        if let Some(name) = &field.serialized_name {
            directives.push(listing::Directive::Export(name.clone()));
            if let Some(mode) = field.sync_mode {
                directives.push(listing::Directive::Sync(name.clone(), mode));
            }
        }
    }
    // The importer keeps which children it created in this variable, so the program has to export it.
    // Why not only when the program lists children: a recompile that drops the last child would drop the
    // variable, and the importer would lose which objects it made before it could destroy them.
    // Serialized field names cannot start with `__`, so no field can take the name.
    directives.push(listing::Directive::Export(
        OWNED_CHILDREN_RECORD.to_string(),
    ));
    let layout = listing::Layout {
        directives,
        trailer: Some(listing::Declaration {
            symbol: OWNED_CHILDREN_RECORD.to_string(),
            ty: "SystemString".to_string(),
        }),
        declared: heap.len(),
        owner: e.buffer.owner_slots.clone(),
        code_exports: entry_labels
            .ordered()
            .iter()
            .map(|(_, name)| (*name).to_string())
            .collect(),
    };
    let assembly = layout.assemble(heap, entry_labels, &[], &[], &[&e.buffer.code]);
    let mut calls = e.crossing.calls(program);
    calls.sort_by(|left, right| {
        (&left.target_prefix, &left.label, &left.accepted).cmp(&(
            &right.target_prefix,
            &right.label,
            &right.accepted,
        ))
    });
    calls.dedup();
    let hole_free_exports = e.crossing.required();
    let mut artifact = Artifact {
        assembly,
        references,
        calls,
        hole_free_exports,
        wire_contracts: e.crossing.wire.clone(),
        scalar_array_result_proofs: e.crossing.result_presence.clone(),
        behaviour_sync_mode: program.behaviour_sync_mode.map(|mode| mode.name()),
        behaviour_namespace: program.behaviour_namespace.clone(),
        sub_behaviour: program.sub_behaviour,
        specializes: None,
        owner,
        children,
        string_choices,
        heap: heap
            .iter()
            .filter_map(|h| {
                h.initializer.clone().map(|value| {
                    let (value, units) = if h.ty == SlotType::STRING {
                        decode_string_initializer(value)
                    } else {
                        (value, None)
                    };
                    HeapEntry {
                        symbol: h.symbol.clone(),
                        ty: h.ty.name(),
                        value,
                        units,
                    }
                })
            })
            .collect(),
        bundle_work: None,
        warnings: Vec::new(),
        extern_sites: Vec::new(),
        claims: Vec::new(),
        number_helpers_called: false,
    };
    let result_signatures = artifact.result_presence_signatures();
    // A signature is `;label(..)->..;`, and the type id lists them between those semicolons.
    if let Some(id) = artifact
        .heap
        .iter_mut()
        .find(|entry| entry.symbol == typeudon_hir::TYPE_ID_SYMBOL)
    {
        for signature in &artifact.hole_free_exports {
            id.value = id
                .value
                .replace(signature, &typeudon_hir::hole_free_signature(signature));
        }
        typeudon_hir::append_result_presence_signatures(
            &mut id.value,
            result_signatures.iter().map(String::as_str),
        );
    }
    (artifact, layout)
}

fn eliminate_sliced_frame_snapshots(e: &mut Emitter<'_>) {
    // After slicing, guards may suspend between the copy and its read.
    // Only saved private frame cells can replace a snapshot across that boundary.
    let frame_slots: HashSet<_> = e.call.frame_slots.values().flatten().copied().collect();
    // Every category of slot is named here. The destructuring has no `..` on purpose, like
    // `async_snapshot_slots::reuse`: adding a category to `SlotFacts` stops this from compiling
    // until someone decides whether its slots may replace a snapshot, so a new category cannot be
    // left out of the exclusions by omission.
    let SlotFacts {
        snapshot_slots,
        declared_local_slots,
        coalescible_results,
        conditional_results,
        fresh_results,
        stack_scratch,
        exception_packet_temps,
        error_object_temps,
        error_values,
        unknown_values: _,
        serialized_strings,
        serialized_nullable_payloads,
        // Constants and converted pairs are never saved frame cells that a snapshot copies into.
        views: _,
        empty_strings: _,
        known_singles: _,
        known_wide: _,
        known_strings: _,
        known_vectors: _,
        // Only cells of declared locals are recorded, which are protected through `declared_local_slots`.
        known_boxes: _,
        joined_number_arms: _,
        // Both cells already have the declared-local frame/snapshot policy.
        saved_index_slots: _,
        named_vector_constants: _,
        // Constants: never written.
        null_objects: _,
        typed_nulls: _,
        // Persistent cells of the program, not frame cells that a snapshot copies into.
        empty_array_backings: _,
        random_state: _,
    } = &e.slots;
    let mut private: HashSet<_> = snapshot_slots
        .iter()
        .chain(declared_local_slots)
        .chain(coalescible_results)
        .chain(conditional_results)
        .chain(fresh_results)
        .copied()
        .filter(|slot| {
            frame_slots.contains(slot)
                && *slot != e.control.pending_exception.0
                && !stack_scratch.contains(slot)
                && !exception_packet_temps.contains(slot)
                && !error_object_temps.contains(slot)
                && !error_values.contains(slot)
                && !e.buffer.owner_slots.contains(slot)
                && !serialized_strings.contains(slot)
                && !serialized_nullable_payloads.contains(slot)
        })
        .collect();
    for frame in e.call.frames.values() {
        private.remove(&frame.return_address);
        private.remove(&frame.thrown);
        private.remove(&frame.exception_packet.0);
        for slot in frame.int32_arguments.iter().flatten() {
            private.remove(slot);
        }
        for slot in frame
            .receiver
            .map(|receiver| receiver.slot)
            .into_iter()
            .chain(
                frame
                    .arguments
                    .iter()
                    .chain(frame.result.iter())
                    .flat_map(|value| [value.payload, value.tag].into_iter().flatten()),
            )
        {
            private.remove(&slot);
        }
    }
    instruction::copies::eliminate_frame_snapshots(
        &mut e.buffer.code,
        snapshot_slots,
        &e.buffer.extern_inputs,
        &private,
    );
}

/// Prints the time since the previous lap to stderr when `TYPEUDON_TIMINGS` is set. Why not the
/// driver's `timed`: the phases of `emit_program` interleave with its locals, so they cannot be
/// wrapped in closures. Also reports the lap's cost attribution when the cost tracer is built in.
pub(crate) fn lap(
    stage: &str,
    since: &mut std::time::Instant,
    budget: &typeudon_hir::budget::CompilationBudget,
) {
    if typeudon_hir::cost::is_enabled() {
        typeudon_hir::cost::boundary(&format!("backend/{stage}"), budget);
    }
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ENABLED.get_or_init(|| std::env::var_os("TYPEUDON_TIMINGS").is_some()) {
        use std::io::Write as _;
        let _ = writeln!(
            std::io::stderr(),
            "typeudon-timing   backend/{stage} {:.1}ms",
            since.elapsed().as_secs_f64() * 1000.0
        );
        *since = std::time::Instant::now();
    }
}

/// The aliases that jump to an entry section, and the alias of the first entry.
type EntryAliases<'p> = (Vec<(LabelId, &'p str)>, Option<&'p str>);

/// How the entries of a program are emitted.
struct EntryShape {
    /// The program has several events, not only a typed alias of one.
    logical_multi: bool,
    /// The body of the sole entry is expanded in place instead of being called.
    direct_entry: bool,
    /// The program is compiled for async slicing.
    sliced: bool,
    completion_slots: entry_completion::CompletionSlots,
}

/// Emits the section of each entry, with a second one for a typed alias that needs its own
/// exception exit. Answers the aliases that jump to a section and the alias of the first entry.
fn emit_entries<'p, 'a: 'p>(
    e: &mut Emitter<'p>,
    program: &'a Program,
    options: &EmitOptions,
    init: &Option<SharedInit>,
    shape: EntryShape,
    entry_labels: &mut Vec<(LabelId, &'a str)>,
) -> Result<EntryAliases<'a>> {
    let modules = &program.modules;
    let EntryShape {
        logical_multi,
        direct_entry,
        sliced,
        completion_slots,
    } = shape;
    // Non-throwing entries can reuse the host body through a distinct jump entry.
    // Every export must have its own instruction address.
    let mut entry_aliases = Vec::new();
    let mut first_alias = None;
    for (index, entry) in program.entries.iter().enumerate() {
        let alias = entry.label.transport_alias();
        let mut transport = false;
        loop {
            let name = if transport {
                alias.unwrap()
            } else {
                entry.label.name()
            };
            let section = if index > 0 || transport {
                let section = e.label();
                e.mark(&section);
                entry_labels.push((section, name));
                Some(section)
            } else {
                None
            };
            let completion = e.begin_entry_completion(completion_slots);
            if sliced {
                e.reset_async_budget();
            }
            if let Some(init) = init {
                let continuation = e.label();
                let address = e.address_slot();
                e.buffer.relocations.push(instruction::LabelAddress {
                    slot: address,
                    label: continuation,
                });
                e.copy(address, init.return_address);
                e.buffer.code.push(Instruction::Jump(init.label));
                e.mark(&continuation);
            } else {
                e.initialize_program_storage(modules)?;
            }
            e.begin_async_peer_entry(entry.label.is_async_peer())?;
            // A compiled caller raises a transport label and reads how it completed.
            let typed = transport || matches!(entry.label, hir::EntryLabel::Transport { .. });
            let unloaded = e.enter_loaded_module(typed)?;
            let returned = if direct_entry {
                let heap_start = e.buffer.heap.len();
                let output = e.expand_function(entry.method, vec![], None)?;
                e.call.frame_slots.get_mut(&entry.method).unwrap().extend(
                    (heap_start..e.buffer.heap.len())
                        .map(SlotId)
                        .filter(|slot| !e.slots.stack_scratch.contains(slot)),
                );
                output
            } else {
                e.invoke(entry.method, vec![])?
            };
            if index == 0
                && !transport
                && options.observe_return
                && let Some(value) = returned
            {
                e.log_value(value, LogLevel::Log)?;
            }
            if let Some(unloaded) = unloaded {
                e.mark(&unloaded);
            }
            let host_event = if transport {
                None
            } else {
                entry.label.host_boundary()
            };
            let reachable = e.end_entry_completion(completion, !logical_multi, host_event)?;
            if !transport && let Some(alias) = alias {
                // A typed caller of a module that did not load gets its error.
                if reachable || e.module_failure.is_some() {
                    // Use a different exception exit, not a heap flag whose value
                    // a nested call or re-entrant host dispatch could overwrite.
                    transport = true;
                    continue;
                }
                // With no edge to the handler, the same body implements both
                // contracts. Only the typed entry pays for the extra jump.
                if let Some(section) = section {
                    entry_aliases.push((section, alias));
                } else {
                    first_alias = Some(alias);
                }
            }
            break;
        }
    }
    Ok((entry_aliases, first_alias))
}

/// A frame that suspends: where it starts and ends, its save point and its atomic regions.
type SlicedBody = (LabelId, LabelId, LabelId, Vec<(LabelId, LabelId)>);

/// Emits the shared frame of every function that has one, in function order, and collects the
/// frames that suspend as the regions slicing cuts.
fn emit_frames(
    e: &mut Emitter<'_>,
    bodies: Vec<call_analysis::FrameBodyPlan>,
    sliced_bodies: &mut Vec<SlicedBody>,
) -> Result<()> {
    use call_analysis::FrameReturnPlan;
    for plan in bodies {
        let id = plan.id;
        let frame = e.call.frames[&id].clone();
        let async_save = if plan.sliced {
            Some(e.async_save_label(id))
        } else {
            None
        };
        e.mark(&frame.label);
        let heap_start = e.buffer.heap.len();
        let atomic_start = e.call.atomic_regions.len();
        let return_storage = if plan.result == FrameReturnPlan::Reuse {
            frame.result
        } else {
            None
        };
        e.call.tail_caller = Some(id);
        e.mode.uncalled_root = plan.uncalled_root;
        let output = e.expand_function_into(
            id,
            frame.arguments.clone(),
            frame.receiver,
            return_storage,
            true,
            false,
        )?;
        e.call.tail_caller = None;
        e.mode.uncalled_root = false;
        if let (Some(output), Some(destination)) = (output, frame.result)
            && (output.payload != destination.payload || output.tag != destination.tag)
        {
            if plan.result == FrameReturnPlan::GuardedCopy {
                let normal = e.label();
                let done = e.label();
                e.push(frame.thrown);
                e.buffer.code.push(Instruction::JumpIfFalse(normal));
                e.buffer.code.push(Instruction::Jump(done));
                e.mark(&normal);
                e.copy_value(output, destination)?;
                e.mark(&done);
            } else {
                e.copy_value(output, destination)?;
            }
        }
        if let Some(save) = async_save {
            let end = e.label();
            e.mark(&end);
            let atomic = e.call.atomic_regions[atomic_start..].to_vec();
            sliced_bodies.push((frame.label, end, save, atomic));
        }
        e.buffer
            .code
            .push(Instruction::JumpIndirect(frame.return_address));
        e.call.frame_slots.get_mut(&id).unwrap().extend(
            (heap_start..e.buffer.heap.len())
                .map(SlotId)
                .filter(|slot| !e.slots.stack_scratch.contains(slot)),
        );
    }
    Ok(())
}

/// Folds what the start of the program computes into the artifact.
#[allow(clippy::too_many_arguments)]
fn fold_entries(
    e: &mut Listing<'_>,
    options: &EmitOptions,
    artifact: &mut Artifact,
    layout: &listing::Layout,
    heap: &[HeapSlot],
    entry_labels: &[(LabelId, &str)],
    slots: &FoldSlots,
    clock: &mut std::time::Instant,
) {
    let code = std::mem::take(&mut e.buffer.code);
    let frames = FrameProtocol {
        stacks: &slots.stacks,
        scratch: &slots.scratch,
        return_addresses: &slots.return_addresses,
        rebuilt: &slots.rebuilt,
    };
    start_fold::fold(
        artifact,
        &start_fold::Program {
            layout,
            code: &code,
            heap,
            names: entry_labels,
        },
        &slots.inputs,
        &frames,
        options.budget,
    );
    lap("start-fold", clock, options.budget);
}

/// Slots in the compact heap, whose order is the listing's declaration order.
struct FoldSlots {
    inputs: Vec<u32>,
    stacks: Vec<Vec<u32>>,
    scratch: Vec<u32>,
    return_addresses: Vec<u32>,
    rebuilt: Vec<(u32, Rebuilt)>,
}

fn fold_slots(
    e: &Listing<'_>,
    compact: &instruction::dead_cells::Compaction,
    boxes: &instruction::box_constants::Boxes,
) -> FoldSlots {
    let number = |cell: SlotId| compact.slot(cell).map(|slot| slot.0 as u32);
    let stacks = e
        .call
        .frame_stacks
        .iter()
        .filter_map(|cells| {
            cells
                .iter()
                .copied()
                .map(number)
                .collect::<Option<Vec<_>>>()
        })
        .collect();
    let scratch = e
        .call
        .frame_scratch
        .iter()
        .copied()
        .filter_map(number)
        .collect();
    let return_addresses = e
        .call
        .frames
        .values()
        .map(|frame| frame.return_address)
        .chain(boxes.return_address)
        .filter_map(number)
        .collect();
    let rebuilt = boxes.cells.iter().map(|(slot, holds)| {
        let kind = match holds {
            Some(boxed) => Rebuilt::Boxed(boxed.name()),
            None if boxes.flag == Some(*slot) => Rebuilt::Flag,
            None => Rebuilt::Cell,
        };
        (number(*slot).expect("box cell survives compaction"), kind)
    });
    FoldSlots {
        inputs: e
            .serialized_fields
            .iter()
            .map(|&slot| number(slot).expect("serialized field survives compaction"))
            .collect(),
        stacks,
        scratch,
        return_addresses,
        rebuilt: rebuilt.collect(),
    }
}

/// Every extern in the code must be one the host admits, including those that frame lowering,
/// slicing and the instruction passes introduced after the operations were checked.
fn require_externs_implemented(
    buffer: &CodeBuffer,
    supported: Option<fn(&str) -> bool>,
) -> Result<()> {
    if supported.is_some() {
        for instruction in buffer
            .code
            .iter()
            .chain(buffer.routines.iter().flat_map(|routine| &routine.code))
        {
            if let Instruction::Extern(signature, _) = instruction {
                mathf::require_implemented(supported, signature)?;
            }
        }
    }
    Ok(())
}

/// One jump label per entry alias, each a root and an exported entry of its own.
fn emit_alias_entries<'a>(
    e: &mut Emitter<'_>,
    entry_aliases: Vec<(LabelId, &'a str)>,
    roots: &mut HashSet<LabelId>,
    entry_labels: &mut Vec<(LabelId, &'a str)>,
) {
    for (target, alias) in entry_aliases {
        let label = e.label();
        e.mark(&label);
        e.buffer.code.push(Instruction::Jump(target));
        roots.insert(label);
        entry_labels.push((label, alias));
    }
}

fn emit_program(
    solved: SolvedProgram<'_, '_>,
    scope: EmitScope,
    audit: &AuditArg,
    trace: Option<&mut SliceTraceReport>,
) -> Result<Artifact> {
    let SolvedProgram {
        program,
        options,
        solved,
        mut clock,
        mut kept,
    } = solved;
    let Lowered {
        listing: mut e,
        mut heap,
        mut entry_labels,
        roots,
        shared_returns,
        mut async_regions,
        async_slots,
        async_budget,
        atomic_async_warning,
        bundle_work,
        mut guard_trace,
        called,
        implicit_printer,
        number_helpers_called,
    } = lower_program(
        program,
        options,
        solved,
        &mut clock,
        audit,
        trace.is_some(),
        scope.result_contracts,
    )?;
    // Why not released where an effort follows, or may follow the printer's replacement: that
    // effort reads it.
    let replaced = implicit_printer && !program.implicit_number_text;
    if !replaced && let Some((kept, false)) = kept.as_mut() {
        **kept = facts::Kept::default();
    }
    if let (Some(budget), Some(slots)) = (async_budget, async_slots) {
        if options.optimize {
            sliced_passes::run(
                &mut e,
                program,
                &mut heap,
                &mut async_regions,
                &slots,
                &entry_labels,
                &shared_returns,
                &roots,
            );
        }
        sliced_passes::describe_calls(&e, &called, &mut async_regions, &roots, options.budget);
        instruction::slicing::apply_async_with_trace(
            &mut e.buffer.code,
            &mut heap,
            &mut e.buffer.relocations,
            &mut e.buffer.labels,
            &async_regions,
            budget,
            slots,
            &e.buffer.extern_inputs,
            options.budget,
            guard_trace.as_mut(),
        )?;
    }
    lap("lowering", &mut clock, options.budget);
    let address_count = e.buffer.relocations.len();
    let serialized = serialized_names(program);
    if options.optimize {
        optimize_instructions(
            &mut e,
            program,
            if async_budget.is_some() {
                Stage::AfterSlicing
            } else {
                Stage::Whole
            },
            &mut heap,
            &entry_labels,
            &shared_returns,
            &roots,
        );
        instruction::dead_arrays::eliminate(&mut unit(&mut e, &mut heap, &serialized, &[]));
    }
    lap("optimize-instructions", &mut clock, options.budget);
    let merged = share_and_prune_cells(&mut e, &heap, &serialized, options.optimize);
    // Block order affects temporary sharing. Leave the allocation intact and
    // finish placement while labels still stand for instruction addresses.
    if options.optimize && async_budget.is_none() && e.buffer.relocations.len() < address_count {
        place_direct_returns(&mut e, &entry_labels);
    }
    let boxes = share_boxes(&mut e, &mut heap, options, &serialized, &mut entry_labels);
    if options.optimize {
        let entries: Vec<LabelId> = entry_labels.iter().map(|(label, _)| *label).collect();
        simplify_jumps(&mut e, &mut heap, &serialized, &entries);
    }
    let exported = instruction::ExportLabels::new(&entry_labels);
    instruction::coalesce_labels(&mut e.buffer.code, &mut e.buffer.relocations, &exported);
    instruction::resolve_addresses(&e.buffer.code, &mut heap, &e.buffer.relocations)?;
    // Frame lowering, slicing and instruction passes may introduce externs after
    // the original operations were checked. Every emitted call must be admitted.
    require_externs_implemented(&e.buffer, options.extern_supported)?;
    if implicit_printer && !program.implicit_number_text {
        return Err(ImplicitPrinter.into());
    }
    // Why before the compaction: the report resolves the cells by the numbers they had while
    // the code was sliced.
    let slice_trace = trace.map(|out| {
        let report = guard_trace.map_or_else(SliceTraceReport::default, |trace| {
            SliceTraceReport::from_layout(&trace, &heap, &merged, &e.buffer.relocations)
        });
        (out, report)
    });
    // The cells merged away or never used are most of the heap. Every table that names a cell
    // by number is dropped here or renamed; what follows reads the code, the heap and symbols.
    e.buffer.relocations = Vec::new();
    let compact = instruction::dead_cells::compact(
        &mut e.buffer.code,
        &mut heap,
        &mut e.buffer.owner_slots,
        &merged,
    );
    drop(merged);
    let slots = fold_slots(&e, &compact, &boxes);
    drop(compact);
    let (mut artifact, layout) = render_artifact(program, &e, &heap, &exported);
    artifact.number_helpers_called = number_helpers_called;
    drop(exported);
    artifact.warnings = divergence::collect(&e.buffer.code);
    artifact.bundle_work = bundle_work;
    artifact.warnings.extend(atomic_async_warning);
    artifact
        .warnings
        .extend(divergence::unexported(&program.unexported_methods));
    if scope.extern_sites {
        artifact.extern_sites = instruction::extern_sites(&e.buffer.code);
    }
    if options.diagnostics.claims {
        artifact.claims = instruction::extern_claims(&e.buffer.code);
    }
    // Nothing left can refuse the program, so no second attempt will want what this one analysed.
    if let Some((kept, _)) = kept {
        *kept = facts::Kept::default();
    }
    lap("render", &mut clock, options.budget);
    // Why not under an async budget: a sliced entry ends at a slice boundary, not at the end of the
    // event, so reaching the end proves nothing about the whole.
    if options.optimize && async_budget.is_none() && !options.no_fold {
        fold_entries(
            &mut e,
            options,
            &mut artifact,
            &layout,
            &heap,
            &entry_labels,
            &slots,
            &mut clock,
        );
    }
    if let Some((out, report)) = slice_trace {
        // Sliced output does not take the start-fold route above. Its resolved
        // relocation cells refer to this final listing. An atomic emit replaces any
        // reused sink with an empty report; rejected attempts never publish here.
        *out = report;
    }
    Ok(artifact)
}
/// Judges the program: every body is analysed as its frame is going to be emitted. The answer
/// plans the emission.
fn admit_program<'p>(
    program: &'p Program,
    analysed: &'p Analysed<'p>,
    options: &EmitOptions<'p>,
) -> Result<call_analysis::FrameSchedule> {
    let facts = &analysed.facts;
    storage_census::fields(program, facts, options.diagnostics);
    scalar_summaries::build(
        program,
        facts,
        options.optimize,
        options.extern_supported,
        options.diagnostics,
    );
    let admission = collect_contracts(program, facts, options)?;
    // Why after the contracts: these two checks inspect facts recorded while the bodies are
    // analysed.
    facts.caught_text.check()?;
    facts.present_undefined.check(program)?;
    let schedule = call_analysis::frame_schedule(
        program,
        facts,
        admission,
        options.optimize,
        analysed.async_budget.is_some(),
    )?;
    if facts
        .implicit_printer
        .load(std::sync::atomic::Ordering::Relaxed)
        && !program.implicit_number_text
    {
        return Err(ImplicitPrinter.into());
    }
    Ok(schedule)
}

/// Lowers a program to its listing. Why apart from the passes on it: everything the analyses
/// hold is released when this returns.
fn lower_program<'a, 'o>(
    program: &'a Program,
    options: &EmitOptions<'o>,
    solved: facts::Solved,
    clock: &mut std::time::Instant,
    audit: &AuditArg,
    traced: bool,
    result_contracts: bool,
) -> Result<Lowered<'a, 'o>> {
    #[cfg(feature = "expansion-counter")]
    EMIT_ATTEMPTS.with(|count| count.set(count.get() + 1));
    let analysed = analyze_program(program, options, solved, clock, audit, result_contracts)?;
    let call_analysis::FrameSchedule {
        logical_multi,
        direct_entry,
        frames,
    } = admit_program(program, &analysed, options)?;
    let Analysed {
        ref facts,
        async_budget,
        shared_async,
    } = analysed;
    let modules = &program.modules;
    let mut e = Emitter::new_with_slicing(program, facts, options.optimize, async_budget.is_some());
    e.extern_supported = options.extern_supported;
    e.no_fold = options.no_fold;
    e.budget = options.budget;
    e.diagnostics = options.diagnostics;
    let bodies = e.prepare_frames(frames)?;
    if shared_async {
        e.prepare_async_jobs();
    } else if !modules.is_empty() {
        e.prepare_module_jobs();
    }
    lap("prepare-frames", clock, options.budget);
    if let Some(budget) = async_budget {
        e.configure_async_budget(budget, options.slice_time_ms)?;
    }
    e.mode.outlined = true;
    e.call.implicit_calls = options.slice_budget.map(|_| HashSet::default());
    // A typed alias may need a second entry body. Module and object storage must
    // still be allocated and initialized just once for both entry contracts.
    let multi = logical_multi
        || program
            .entries
            .iter()
            .any(|entry| entry.label.transport_alias().is_some());
    let completion_slots = e.completion_slots();
    // Several events share one initialization of module and field storage. It is emitted once
    // after the entry sections and each entry calls it; a single entry keeps it inline.
    let init = if multi {
        let start = e.buffer.code.len();
        e.initialize_program_storage(modules)?;
        Some(SharedInit {
            code: e.buffer.code.drain(start..).collect(),
            label: e.label(),
            return_address: e.address_slot(),
        })
    } else {
        None
    };
    let mut entry_labels: Vec<(LabelId, &str)> = Vec::new();
    let (mut entry_aliases, first_alias) = emit_entries(
        &mut e,
        program,
        options,
        &init,
        EntryShape {
            logical_multi,
            direct_entry,
            sliced: async_budget.is_some(),
            completion_slots,
        },
        &mut entry_labels,
    )?;
    let mut sliced_bodies = Vec::new();
    emit_frames(&mut e, bodies, &mut sliced_bodies)?;
    lap("frames", clock, options.budget);
    // Saved-index receipts certify emission-time lexical places only. Never carry an old
    // payload/tag pair through the instruction passes or into a later handler emission.
    // Handler captures have their own storage, and any later local declaration must issue
    // its own certificate from its actual initializer and live cells.
    e.slots.saved_index_slots.clear();
    if async_budget.is_some() && options.optimize {
        // Before the temporaries are shared: a conversion nothing reads is then still the only
        // occurrence of its cell, and would otherwise be saved by the slices it lives across.
        instruction::unread_stores::eliminate_widenings(
            &mut e.buffer.code,
            e.buffer.heap.as_slice(),
            &serialized_names(program),
        );
        eliminate_sliced_frame_snapshots(&mut e);
        async_snapshot_slots::reuse(&mut e, init.as_ref());
    }
    let async_slots = async_budget.map(|_| e.async_budget_slots());
    let (async_entries, snapshot_plans) = e.finish_async_jobs(init.as_ref())?;
    entry_labels.extend(async_entries);
    let async_regions: Vec<_> = sliced_bodies
        .into_iter()
        .map(
            |(start, end, save, atomic)| instruction::slicing::AsyncRegion {
                start,
                end,
                save,
                atomic,
                snapshot: snapshot_plans[&save].clone(),
            },
        )
        .collect();
    // The shared initialization and the outlined routines return through cells whose only writes
    // are label-address copies seeded by relocations, the same as a frame's return cell.
    let mut shared_returns = HashSet::default();
    if let Some(init) = &init {
        shared_returns.insert(init.return_address);
    }
    shared_returns.extend(
        e.buffer
            .routines
            .iter()
            .map(|routine| routine.return_address),
    );
    let mut roots: HashSet<LabelId> = e.call.frames.values().map(|frame| frame.label).collect();
    roots.extend(e.buffer.routines.iter().map(|routine| routine.label));
    roots.extend(init.iter().map(|init| init.label));
    roots.extend(entry_labels.iter().map(|(label, _)| *label));
    let mut called: Vec<frame_liveness::Routine> = e
        .buffer
        .routines
        .iter()
        .map(|routine| frame_liveness::Routine {
            label: routine.label,
            return_address: routine.return_address,
        })
        .collect();
    let routines = called.len();
    for routine in std::mem::take(&mut e.buffer.routines) {
        e.mark(&routine.label);
        e.buffer.code.extend(routine.code);
        e.buffer
            .code
            .push(Instruction::JumpIndirect(routine.return_address));
    }
    if let Some(init) = init {
        called.push(frame_liveness::Routine {
            label: init.label,
            return_address: init.return_address,
        });
        e.mark(&init.label);
        e.buffer.code.extend(init.code);
        e.buffer
            .code
            .push(Instruction::JumpIndirect(init.return_address));
    }
    require_externs_implemented(&e.buffer, options.extern_supported)?;
    tail_calls::eliminate(
        &mut e.buffer.code,
        &mut e.buffer.relocations,
        &e.call.tail_calls,
    );
    if let Some((label, return_address)) = e.lower_call_stack(&called[..routines], &roots)? {
        roots.insert(label);
        shared_returns.insert(return_address);
    }
    let entry = e.label();
    e.buffer.code.insert(0, Instruction::Label(entry));
    let heap = std::mem::take(&mut e.buffer.heap).into_vec();
    entry_labels.insert(0, (entry, program.entries[0].label.name()));
    if let Some(alias) = first_alias {
        entry_aliases.push((entry, alias));
    }
    emit_alias_entries(&mut e, entry_aliases, &mut roots, &mut entry_labels);
    let guard_trace = (traced && async_budget.is_some()).then(|| {
        instruction::slicing::GuardTrace::with_pending_exception(e.control.pending_exception.0)
    });
    let (atomic_async_warning, bundle_work) = e
        .call
        .implicit_calls
        .as_ref()
        .map(|calls| atomic_async_warning(facts, async_budget.is_some(), calls))
        .unwrap_or_default();
    Ok(Lowered {
        heap,
        entry_labels,
        roots,
        shared_returns,
        async_regions,
        async_slots,
        async_budget,
        bundle_work,
        atomic_async_warning,
        guard_trace,
        called,
        implicit_printer: facts
            .implicit_printer
            .load(std::sync::atomic::Ordering::Relaxed),
        number_helpers_called: facts
            .number_helpers_called
            .load(std::sync::atomic::Ordering::Relaxed),
        listing: Listing {
            serialized_fields: program
                .fields
                .iter()
                .filter(|field| field.serialized_name.is_some())
                .map(|field| e.storage.fields[&field.identity].value.slot())
                .collect(),
            crossing: crossing::Crossing::new(program, facts),
            buffer: e.buffer,
            slots: e.slots,
            call: CallState {
                frames: e.call.frames,
                frame_slots: e.call.frame_slots,
                frame_stacks: e.call.frame_stacks,
                frame_scratch: e.call.frame_scratch,
                ..CallState::default()
            },
            extern_supported: options.extern_supported,
            budget: options.budget,
            diagnostics: options.diagnostics,
        },
    })
}

impl<'p> Emitter<'p> {
    fn new(
        program: &'p Program,
        facts: &'p ProgramFacts<'p>,
        optimize_number_inputs: bool,
    ) -> Self {
        Self::new_with_slicing(program, facts, optimize_number_inputs, false)
    }
    /// Whether the code being emitted lies in a sliced frame: a frame that can suspend, which is
    /// the frame of the first function of the call chain since callees are expanded into it.
    /// Why per function: a function that never suspends is not cut, so the passes that a slice
    /// boundary would break stay on there.
    fn sliced(&self) -> bool {
        self.slicing
            && self.call.calls.first().is_some_and(|function| {
                self.methods[function].is_async
                    || self.facts.suspending_functions.contains(function)
            })
    }

    fn new_with_slicing(
        program: &'p Program,
        facts: &'p ProgramFacts<'p>,
        optimize_number_inputs: bool,
        slicing: bool,
    ) -> Self {
        let mut emitter = Self {
            program,
            buffer: CodeBuffer::default(),
            proof: ProofState::default(),
            call: CallState {
                expansion: inlining::ExpansionState::new(),
                ..CallState::default()
            },
            control: ControlStack {
                scopes: vec![],
                breakables: vec![],
                handlers: vec![],
                finalizers: vec![],
                exception_exit: None,
                pending_exception: completion::ExceptionPacket(SlotId(0)),
                caught_exceptions: HashMap::default(),
                promise_rethrows: HashMap::default(),
                promise_return: None,
                packet_scopes: Vec::new(),
                live_map_loops: Vec::new(),
                map_walks: Vec::new(),
                deferred_lengths: Vec::new(),
            },
            optimize_number_inputs,
            slicing,
            extern_supported: None,
            no_fold: false,
            budget: typeudon_hir::budget::CompilationBudget::unlimited(),
            diagnostics: typeudon_hir::diagnostics::Diagnostics::disabled(),
            facts,
            methods: &program.functions,
            objects: &program.objects,
            module_failure: None,
            header_numbers: object::HeaderNumbers::default(),
            map_walk_head: None,
            map_walks_interleave: false,
            int32_counters: HashSet::default(),
            decided_comparisons: HashMap::default(),
            int32_saturating: HashSet::default(),
            uint32_locals: HashSet::default(),
            loop_counters: HashSet::default(),
            int32_shadows: HashMap::default(),
            string_tests: HashMap::default(),
            uint32_shadows: HashMap::default(),
            typed_array_lengths: HashMap::default(),
            byte_word_values: HashMap::default(),
            descriptor_shadows: HashMap::default(),
            grown_cell: None,
            int64_bigints: HashSet::default(),
            int64_shadows: HashMap::default(),
            slots: SlotFacts::default(),
            storage: StorageState::default(),
            mode: EmitMode::default(),
            async_jobs: None,
            draining_queue: None,
            unobserved: None,
            #[cfg(feature = "type-audit")]
            audit: facts.type_audit.clone(),
        };
        emitter.control.pending_exception = completion::ExceptionPacket(emitter.object_slot());
        if !program.objects.owner_reference_shapes.is_empty() {
            emitter.storage.owner_reference_cookie = Some(emitter.object_slot());
        }
        // Allocated before any root is cloned, so that every root links its walks in one list.
        let reach = map::walk_reach(program);
        emitter.map_walks_interleave = reach == MapWalk::Suspended;
        if reach != MapWalk::Local {
            emitter.map_walk_head = Some(emitter.object_slot());
        }
        // Before any root, so that every store records into the one cell the reads test.
        if facts.array_layout.tracks_growth() {
            let cell = emitter.heap_cell("array_grew", "SystemBoolean");
            emitter.buffer.heap[cell.0].initializer = Some("false".into());
            emitter.grown_cell = Some(cell);
        }
        for field in &program.fields {
            let mut value = emitter.allocate(field.ty);
            // Keep the cross-program managed-reference carriers declared as Object.
            // Their runtime values are arrays, but copying a foreign descriptor into
            // an ObjectArray slot can change its publicly reported Udon type.
            if matches!(
                field.identity,
                hir::ASYNC_PEER_CONTEXT | hir::ASYNC_PEER_STAGE | hir::ASYNC_PEER_RESULT
            ) || program.receives_descriptor(field)
            {
                emitter.buffer.heap[value.slot().0].ty = "SystemObject".into();
            }
            if matches!(
                field.ty.payload,
                Some(PayloadKind::Array(
                    ArrayElementKind::Scalar(_)
                        | ArrayElementKind::Int32Number
                        | ArrayElementKind::Int64BigInt
                        | ArrayElementKind::NullHoles(_)
                        | ArrayElementKind::SparseNullableScalar(_)
                        | ArrayElementKind::NullableScalar(_)
                ))
            ) {
                value.array_density = if facts.array_layout.dense_field(field.identity) {
                    ArrayDensity::Dense
                } else {
                    ArrayDensity::Sparse
                };
            } else if facts.array_layout.sparse_record_field(field.identity) {
                value.array_density = ArrayDensity::Sparse;
            }
            // Constant fields use heap metadata; reference initializers run behind
            // the persistent bootstrap guard, never on each method invocation.
            let tag = match &field.initializer {
                FieldInitializer::ScalarLiteral(_, literal) => {
                    emitter.buffer.heap[value.slot().0].initializer = Some(
                        if field.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String)) {
                            escape_string_initializer(literal.clone())
                        } else {
                            literal.clone()
                        },
                    );
                    0
                }
                FieldInitializer::LoneSurrogateString(units) => {
                    emitter.buffer.heap[value.slot().0].initializer =
                        Some(lone_surrogate_initializer(units));
                    0
                }
                FieldInitializer::Null => 1,
                FieldInitializer::Undefined | FieldInitializer::Runtime(_) => 2,
            };
            if let Some(slot) = value.tag {
                emitter.buffer.heap[slot.0].initializer = Some(tag.to_string());
            }
            emitter.hold_field_in_int32(facts, field, value);
            if let Some(name) = &field.serialized_name {
                let slot = value.slot();
                emitter.buffer.heap[slot.0].symbol = name.clone();
                emitter.buffer.heap[slot.0].kind = SlotKind::Exported;
                if field.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String)) {
                    emitter.slots.serialized_strings.insert(slot);
                    if field.ty.nullable() {
                        emitter.slots.serialized_nullable_payloads.insert(slot);
                    }
                    if matches!(field.initializer, FieldInitializer::Null) {
                        emitter.buffer.heap[slot.0].initializer = None;
                    }
                }
                // Why every exported nullable native array: another program reads it as the
                // reference alone (a result of a behaviour call), so an absent store has to
                // leave it null.
                if matches!(field.ty.payload, Some(PayloadKind::TypedArray(_)))
                    || (field.ty.nullable()
                        && matches!(field.ty.payload, Some(PayloadKind::NativeArray(_))))
                {
                    emitter.slots.serialized_nullable_payloads.insert(slot);
                }
            }
            Arc::make_mut(&mut emitter.storage.fields).insert(
                field.identity,
                StoragePlace {
                    value,
                    mutable: field.mutable,
                    stable_reference: false,
                    known_number: None,
                },
            );
        }
        // Unoptimized output keeps every instance in a cell array of its own. A sliced program can
        // suspend any body, so two instances could be alive at once.
        if optimize_number_inputs && !slicing {
            let mut shapes: Vec<_> = facts.fixed_objects.iter().copied().collect();
            shapes.sort_unstable();
            for shape in shapes {
                let handle = emitter.heap_cell("fixed_object", "SystemObjectArray");
                // The constructor's view of a field adds undefined to the Ready type, and the analysis
                // admits only Scalar and constructed-value fields, whose Ready type always exists.
                let cells: Vec<Value> = program.objects.shapes[&shape]
                    .iter()
                    .filter_map(|field| Some((field.writable_value().ok()?.0, field.identity())))
                    .map(|(ty, identity)| {
                        let mut cell = emitter.allocate(ValueType {
                            undefined: true,
                            ..ty
                        });
                        // The payload of an Int32 field is an Int32 cell (`int32_field`).
                        if ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
                            && !ty.null
                            && matches!(
                                emitter.field_cell(facts, shape, identity),
                                analysis::numeric_storage::Carrier::Int32
                                    | analysis::numeric_storage::Carrier::Int32Bits
                            )
                        {
                            cell.payload = emitter
                                .allocate(ValueType::plain(ScalarKind::UdonInt))
                                .payload;
                        }
                        // So is the payload of an Int64 field (`int64_field`).
                        if ty.payload == Some(PayloadKind::Scalar(ScalarKind::BigInt))
                            && !ty.null
                            && facts.storage.int64_field(shape, identity)
                        {
                            cell.payload = emitter
                                .allocate(ValueType::plain(ScalarKind::UdonLong))
                                .payload;
                        }
                        cell
                    })
                    .collect();
                let lengths = program.objects.shapes[&shape]
                    .iter()
                    .filter_map(|field| field.writable_value().ok())
                    .map(|(ty, _)| {
                        matches!(ty.payload, Some(PayloadKind::TypedArray(_))).then(|| {
                            emitter
                                .allocate(ValueType::plain(ScalarKind::Number))
                                .slot()
                        })
                    })
                    .collect();
                let int32_lengths = program.objects.shapes[&shape]
                    .iter()
                    .filter_map(|field| field.writable_value().ok())
                    .map(|(ty, _)| {
                        matches!(ty.payload, Some(PayloadKind::TypedArray(_))).then(|| {
                            emitter
                                .allocate(ValueType::plain(ScalarKind::UdonInt))
                                .slot()
                        })
                    })
                    .collect();
                for (field, cell) in program.objects.shapes[&shape]
                    .iter()
                    .filter(|field| field.writable_value().is_ok())
                    .zip(&cells)
                {
                    let ReadyField::ConstructedValue { identity, ty, .. } = field else {
                        continue;
                    };
                    let (Some(PayloadKind::Array(element)), Some(owner)) =
                        (ty.payload, cell.payload)
                    else {
                        continue;
                    };
                    if !facts.shadow_fields.contains(identity) {
                        continue;
                    }
                    let backing =
                        emitter.heap_cell("shadow_backing", &array::backing_type_name(element));
                    let length = emitter.heap_cell("shadow_length", "SystemInt32");
                    let density = if facts.array_layout.dense_object_field(*identity)
                        || facts.array_layout.lean_field(*identity)
                    {
                        ArrayDensity::Dense
                    } else if facts.array_layout.sparse_object_field(*identity) {
                        ArrayDensity::Sparse
                    } else {
                        ArrayDensity::Unknown
                    };
                    let presence = emitter
                        .keeps_presence_cell(element, density)
                        .then(|| emitter.heap_cell("shadow_presence", "SystemBooleanArray"));
                    emitter.descriptor_shadows.insert(
                        owner,
                        array::DescriptorShadow {
                            owner,
                            backing: Some(backing),
                            length,
                            presence,
                            owns_length: false,
                        },
                    );
                }
                Arc::make_mut(&mut emitter.storage.fixed_objects).insert(
                    shape,
                    object::FixedObject {
                        handle,
                        cells,
                        lengths,
                        int32_lengths,
                    },
                );
            }
        }
        emitter
    }
}

/// Module and field initialization yields the same storage for every root that shares a mode,
/// so it runs once per mode and each root starts from a copy of the result.
struct InitializedEmitters<'p> {
    program: &'p Program,
    facts: &'p ProgramFacts<'p>,
    optimize: bool,
    slicing: bool,
    extern_supported: Option<fn(&str) -> bool>,
    no_fold: bool,
    diagnostics: &'p typeudon_hir::diagnostics::Diagnostics,
    templates: HashMap<bool, Emitter<'p>>,
    validation: call_analysis::SharedValidation,
}
impl<'p> InitializedEmitters<'p> {
    fn new(program: &'p Program, facts: &'p ProgramFacts<'p>, options: &EmitOptions<'p>) -> Self {
        Self {
            program,
            facts,
            optimize: options.optimize,
            slicing: options.slice_budget.is_some()
                && program.functions.values().any(|function| function.is_async),
            extern_supported: options.extern_supported,
            no_fold: options.no_fold,
            diagnostics: options.diagnostics,
            templates: HashMap::default(),
            validation: Default::default(),
        }
    }
    /// Builds the template of a mode, so that `fresh` can start roots of it from several threads.
    fn prepare(&mut self, validating: bool) -> Result<()> {
        if !self.templates.contains_key(&validating) {
            let mut emitter =
                Emitter::new_with_slicing(self.program, self.facts, self.optimize, self.slicing);
            emitter.extern_supported = self.extern_supported;
            emitter.no_fold = self.no_fold;
            emitter.diagnostics = self.diagnostics;
            emitter.mode.validating = validating;
            emitter.initialize_program_storage(&self.program.modules)?;
            emitter.buffer.heap.share();
            emitter.buffer.code = Vec::new();
            self.templates.insert(validating, emitter);
        }
        Ok(())
    }
    fn fresh(&self, validating: bool) -> Emitter<'p> {
        let mut emitter = self.templates[&validating].clone();
        // Roots here only settle contracts, so the initialization code is never read again.
        emitter.buffer.code.clear();
        if validating {
            emitter.call.shared_validation = Some(self.validation.clone());
        }
        emitter
    }
}

/// The widest storage each parameter takes in any call the contracts record: the join of the
/// storage of every call, and of the frame's own, which is allocated from the joined arguments.
fn parameter_bounds(
    program: &Program,
    contracts: &HashMap<FunctionId, FrameContract>,
) -> HashMap<BindingId, ValueType> {
    let mut bounds = HashMap::default();
    for (id, contract) in contracts {
        let function = &program.functions[id];
        for ((parameter, argument), calls) in function
            .parameters
            .iter()
            .zip(&contract.arguments)
            .zip(&contract.storage)
        {
            let bound = calls.and_then(|calls| {
                let frame = nullable::parameter_storage(parameter.ty, argument.ty).ok()?;
                calls.join(frame).ok()
            });
            if let Some(bound) = bound {
                bounds.insert(parameter.binding, bound);
            }
        }
    }
    bounds
}

struct Admission {
    contracts: HashMap<FunctionId, FrameContract>,
    /// The retained bodies that no entry reaches.
    uncalled: HashSet<FunctionId>,
}

/// Validates every body, then settles the frames of the functions the entries reach and those of
/// the retained bodies they do not. Once the contracts exist it settles the expression types
/// from them.
fn collect_contracts<'p>(
    program: &'p Program,
    facts: &'p ProgramFacts<'p>,
    options: &EmitOptions<'p>,
) -> Result<Admission> {
    let methods = &program.functions;
    admission::constructors(program, facts)?;
    admission::modules(program, facts)?;
    admission::promises(program, facts)?;
    hir::catch_mutations::validate(program)?;
    admission_carriers::check(program)?;
    admission_operands::check(program, facts)?;
    admission_places::check(program, facts)?;
    admission_stores::check(program, facts)?;
    debug_assert!(
        methods
            .iter()
            .all(|(identity, function)| *identity == function.id)
    );
    let mut templates = InitializedEmitters::new(program, facts, options);
    // Uncalled bodies must not hide unsupported syntax or recursive call cycles.
    let mut identities: Vec<_> = methods.keys().copied().collect();
    identities.sort_unstable();
    templates.prepare(true)?;
    templates.prepare(false)?;
    // Why the entries run beside the validation: the validators and the entry expansion each start
    // from their own template and share nothing, and the expansion is the one sequential stretch.
    // Why every root runs even when an earlier one fails: the roots are independent of one another,
    // and the error reported is the first in the order of the identities, as when they ran in turn.
    let (validated, preparation) = parallel::install(|| {
        parallel::join(
            || {
                let validate = |ids: &[FunctionId]| -> Result<()> {
                    let mut validator = templates.fresh(true);
                    for &identity in ids {
                        let arguments = methods[&identity]
                            .parameters
                            .iter()
                            .map(|parameter| validator.allocate(parameter.ty))
                            .collect();
                        let receiver = methods[&identity]
                            .object_shape
                            .map(|shape| validator.symbolic_ready_object(shape));
                        validator.invoke_with_receiver(identity, arguments, receiver)?;
                        validator.analyze_deferred_calls()?;
                    }
                    require_externs_implemented(&validator.buffer, options.extern_supported)
                };
                parallel::map(
                    &component_roots(&facts.call_graph, identities.clone()),
                    |ids| validate_root(ids, &validate),
                )
            },
            || -> Result<Emitter<'p>> {
                let mut preparation = templates.fresh(false);
                for entry in program.entry_ids() {
                    preparation.invoke(entry, vec![])?;
                }
                preparation.analyze_deferred_calls()?;
                preparation.call_through_frames(HashSet::default());
                preparation.settle_frames()?;
                require_externs_implemented(&preparation.buffer, options.extern_supported)?;
                Ok(preparation)
            },
        )
    });
    let mut validated: HashMap<_, _> = validated.into_iter().flatten().collect();
    for identity in &identities {
        // A component's answer is under its first member only.
        if let Some(found) = validated.remove(identity) {
            found?;
        }
    }
    let mut preparation = preparation?;
    let contracts = std::mem::take(&mut preparation.call.contracts);
    // The symbolic validation above still visits every definition, including bodies that
    // cannot execute. Only an emitted body needs a concrete argument/result contract.
    // Keep the Behaviour's standalone methods under their existing validation policy,
    // as well as constructors and implicit runtime helpers. Views have already been
    // lowered to direct dispatch calls; their metadata is not an executable root.
    // Follow even dead syntactic edges of retained bodies: emission may name those frames.
    let roots = methods
        .values()
        .filter(|function| !facts.inlined_sliced.contains(&function.id))
        .filter_map(|function| {
            (matches!(
                function.kind,
                CallableKind::InstanceMethod | CallableKind::Constructor
            ) || facts.call_graph.entry_reachable(function.id))
            .then_some(function.id)
        });
    let retained = facts.call_graph.reachable_from(
        roots
            .chain(call_graph::implicit_functions(program))
            .chain(helper_links::initializer_calls(&facts.index))
            .chain(preparation.call.invoked.iter().copied())
            .chain(contracts.keys().copied())
            .filter(|id| methods.contains_key(id)),
    );
    let mut unused: Vec<_> = retained
        .iter()
        .copied()
        .filter(|id| !preparation.call.invoked.contains(id) && !facts.inlined_sliced.contains(id))
        .collect();
    unused.sort_unstable();
    let mut analyzer = templates.fresh(false);
    analyzer.mode.uncalled_root = true;
    analyzer.call.contracts = contracts;
    // Why the frames the entries settled are fixed: a body that nothing calls passes its
    // arguments to them without a real holder.
    analyzer.call_through_frames(std::mem::take(&mut preparation.call.invoked));
    for &id in &unused {
        let arguments = uncalled_arguments(&mut analyzer, id);
        let receiver = analyzer.frame_receiver(&methods[&id]);
        analyzer.invoke_with_receiver(id, arguments, receiver)?;
        analyzer.analyze_deferred_calls()?;
    }
    analyzer.settle_frames()?;
    let mut contracts = std::mem::take(&mut analyzer.call.contracts);
    // A retained definition may not have a contract (for example a direct entry).
    for id in retained {
        let function = &methods[&id];
        contracts.entry(id).or_insert_with(|| FrameContract {
            storage: vec![None; function.parameters.len()],
            arguments: function
                .parameters
                .iter()
                .map(|p| ValueContract::unknown(p.ty))
                .collect(),
            result: match function.return_kind {
                ReturnKind::Void => {
                    program
                        .objects
                        .constructors
                        .iter()
                        .find_map(|(shape, constructor)| {
                            (*constructor == id)
                                .then_some(ValueContract::unknown(ValueType::object(*shape)))
                        })
                }
                ReturnKind::Value(ty) => Some(ValueContract::unknown(ty)),
            },
        });
    }
    drop(preparation);
    facts.settle_parameter_storage(&parameter_bounds(program, &contracts));
    Ok(Admission {
        contracts,
        uncalled: unused.into_iter().collect(),
    })
}

/// The arguments of a body that nothing calls: the declared types, and the lengths its reads of
/// reference arrays require of a caller.
fn uncalled_arguments(analyzer: &mut Emitter<'_>, id: FunctionId) -> Vec<Value> {
    let requirements = analyzer.facts.reference_requirements.get(&id);
    analyzer.program.functions[&id]
        .parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            let mut value = analyzer.allocate(parameter.ty);
            if let Some(minimum) = requirements
                .and_then(|requirements| requirements.get(position))
                .copied()
                .flatten()
            {
                value.array_bounds = ArrayBounds::length(minimum);
            }
            value
        })
        .collect()
}

/// Validates the root `ids`; the answer is filed under its first member. Why a failed root of
/// several is validated again member by member: the error reported is then the one of the first
/// member, by identity, that fails on its own.
fn validate_root(
    ids: &[FunctionId],
    validate: &impl Fn(&[FunctionId]) -> Result<()>,
) -> Vec<(FunctionId, Result<()>)> {
    match validate(ids) {
        Err(_) if ids.len() > 1 => ids.iter().map(|&id| (id, validate(&[id]))).collect(),
        found => vec![(ids[0], found)],
    }
}

/// The functions of `ordered` grouped into the roots they are validated as: the members of a
/// recursive component form one, placed where its last member is, because the expansion of each
/// member covers the whole component.
fn component_roots(graph: &call_graph::Analysis, ordered: Vec<FunctionId>) -> Vec<Vec<FunctionId>> {
    let component = |id: FunctionId| graph.recursive(id).then(|| graph.component(id));
    let mut last = HashMap::default();
    for (position, &id) in ordered.iter().enumerate() {
        if let Some(component) = component(id) {
            last.insert(component, position);
        }
    }
    let mut members: HashMap<_, Vec<FunctionId>> = HashMap::default();
    let mut roots = Vec::new();
    for (position, id) in ordered.into_iter().enumerate() {
        let Some(component) = component(id) else {
            roots.push(vec![id]);
            continue;
        };
        members.entry(component).or_default().push(id);
        if last[&component] == position {
            roots.push(members.remove(&component).expect("pushed above"));
        }
    }
    roots
}

fn definitely_returns(statements: &[Stmt]) -> bool {
    completion_flow::no_fallthrough(statements)
}
