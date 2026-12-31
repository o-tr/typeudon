//! Folding from a program's declarations and its header heap, the form the
//! compiler emits, instead of ready-made VM values.
use crate::fold::{Barrier, Bindings, Limits, Stop};
use rustc_hash::FxHashSet;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use typeudon_fold_core::Value;
mod replay_storage;
use replay_storage::{ReplayStorage, RetainedCuts};
use typeudon_fold_core::udon_type::{
    Class, Spelled as HeaderText, UdonType, round_tripping_scalar, state_bits,
};

/// One entry of the header heap: a symbol, its declared type and the
/// initializer text (decimal for integers, `true`/`false`, sixteen hex digits
/// of the bits for a double, the text itself for a String).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    pub symbol: String,
    pub ty: String,
    pub value: String,
}

/// A slot the entry leaves with a value other than its initial one, in the
/// same text form as [`Declared`].
pub type Write = Declared;

/// An array the entry leaves behind. A header cannot spell an array, so it is replayed by
/// allocating it and storing its elements one by one.
#[derive(Debug, PartialEq, Eq)]
pub struct ArrayWrite {
    /// The slot that holds the array during the replay: the changed slot it was found in, or, for
    /// an array that only another array holds, a slot the replay declares (`temporary`).
    pub symbol: String,
    pub temporary: bool,
    /// The slot's type, such as `SystemInt32Array`.
    pub ty: String,
    /// The element type, such as `SystemInt32`; `SystemObject` for an array of references.
    pub element_ty: String,
    pub elements: Vec<ArrayElement>,
}

/// The arrays of a fold and the pairs of slots that hold the same one.
/// What `Replay::writes` leaves to replay besides the arrays.
struct Replayed {
    writes: Vec<Write>,
    boxed: Vec<Write>,
    nulls: Vec<(String, String)>,
    cultures: Vec<String>,
    arrays: ArrayWrites,
}

type ArrayWrites = (Vec<ArrayWrite>, Vec<(String, String)>);

/// An element that the allocation does not already provide as the default of its type.
#[derive(Debug, PartialEq, Eq)]
pub enum ArrayElement {
    Default,
    /// A number, a flag or a string, in header text form.
    Scalar(Write),
    /// The array at this position of [`Fold::arrays`].
    Array(usize),
}

/// The extern that produces the one culture the host models, `Value::CultureInfo`.
pub const INVARIANT_CULTURE_EXTERN: &str =
    "SystemGlobalizationCultureInfo.__get_InvariantCulture__SystemGlobalizationCultureInfo";

/// One call of a replayable extern: its signature and its operands, each a slot of the header
/// heap and the value the slot held at the call.
#[derive(Debug, PartialEq, Eq)]
pub struct ReplayedCall {
    pub signature: String,
    pub operands: Vec<Write>,
}

/// How a replay treats a cell of [`FrameProtocol::rebuilt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rebuilt {
    /// The flag that says the others are there. Never replayed: left false, the next entry makes
    /// them again, and no code an entry resumes in reads it.
    Flag,
    /// Replayed only when code of the entry that still runs reads it.
    Cell,
    /// Such a cell holding a box of the named type, which the heap of an enum-holding program
    /// does not tell.
    Boxed(String),
}

/// What the compiler knows about its own call frames, for the fold to use instead of
/// rediscovering it from slot names.
#[derive(Clone, Copy, Debug, Default)]
pub struct FrameProtocol<'a> {
    /// The cells of each frame stack, its depth first. They hold the frames of calls that have
    /// returned once the depth is back where it began.
    pub stacks: &'a [Vec<u32>],
    /// The slots a function jumps back through: a call copies the address of its continuation
    /// into one and jumps to the function, and the function ends with an indirect jump through it.
    pub return_addresses: &'a [u32],
    /// Cells the frame code uses as temporaries. Unlike the stacks they need not come back to
    /// where they began, and a function's summary leaves them out: their values follow the depth.
    pub scratch: &'a [u32],
    /// Cells whose values every entry that reads them makes again first: the boxes of constants
    /// and what makes them.
    pub rebuilt: &'a [(u32, Rebuilt)],
}

impl<'a> FrameProtocol<'a> {
    pub(crate) fn cells(&self) -> impl Iterator<Item = u32> {
        self.stacks
            .iter()
            .flatten()
            .chain(self.scratch)
            .chain(self.return_addresses)
            .copied()
            .chain(self.rebuilt.iter().map(|(slot, _)| *slot))
    }

    pub fn stacks(stacks: &'a [Vec<u32>]) -> Self {
        Self {
            stacks,
            return_addresses: &[],
            scratch: &[],
            rebuilt: &[],
        }
    }
}

/// What a completed entry amounts to.
#[derive(Debug, PartialEq, Eq)]
pub struct Fold {
    /// Instructions the entry executed.
    pub steps: u64,
    /// Every slot whose final value differs from its initial one, in declaration order, except
    /// the frames and helper cells the entry is done with. A changed slot that must be replayed
    /// but has no header form (an object, an array of an unsupported element type) is a
    /// [`Barrier::Fault`]; arrays are in [`Fold::arrays`].
    pub writes: Vec<Write>,
    /// The Object slots that hold a number, a flag or a string without having taken its type, as an
    /// element of an array of references read through `__Get__` does. A copy would retype the slot,
    /// so the replay stores each value in an array of references and reads it back.
    pub boxed: Vec<Write>,
    /// The slots, with their declared types, that the run left null after a header gave them
    /// another value. The replay copies a null slot of the same type.
    pub nulls: Vec<(String, String)>,
    /// The slots that hold the invariant culture, which no header spells: the replay calls
    /// [`INVARIANT_CULTURE_EXTERN`] with each as its result.
    pub cultures: Vec<String>,
    /// The changed slots that hold an array, in declaration order.
    pub arrays: Vec<ArrayWrite>,
    /// Pairs of a slot and another slot that holds the same array or string, which the replay
    /// copies.
    pub array_aliases: Vec<(String, String)>,
    /// The calls of replayable externs the entry made, in order, with the values of their
    /// operands at the time of each call.
    pub effects: Vec<ReplayedCall>,
}

fn parse(entry: &Declared) -> Result<(Value, &'static str), String> {
    let text = entry.value.as_str();
    if let Some(row) = UdonType::named(&entry.ty)
        && let Some(read) = row.read
    {
        return Ok((read(text)?, row.core));
    }
    if let Some((element, array_core)) = constant_array(&entry.ty)
        && let Some(read) = element.read
    {
        let values = text.split(',').map(read).collect::<Result<Vec<_>, _>>()?;
        let array = typeudon_fold_core::containers::Array::new(element.core, values);
        return Ok((Value::Array(array), array_core));
    }
    Err(format!("unsupported initializer type: {}", entry.ty))
}

/// The element type and .NET name of an array type a header may start: the program only copies
/// from such an array, and no instruction stores into it.
fn constant_array(ty: &str) -> Option<(&'static UdonType, &'static str)> {
    let element = ty.strip_suffix("Array").and_then(UdonType::named)?;
    Some((element, element.constant_array?))
}

fn zero(ty: &str) -> Option<(Value, &'static str)> {
    UdonType::named(ty).map(|row| ((row.zero)(), row.core))
}

/// The text form of a final value, if it has a header type.
fn header_text<'a>(ty: &str, value: &'a Value) -> Option<HeaderText<'a>> {
    (UdonType::named(ty)?.write?)(value)
}

/// Evaluates a listing that ends the run at a cut of the entry: the code after the
/// cut is another exported label, and the frames the run leaves are in use there, so the replay
/// keeps the ones that code mentions as a run that stopped in front of a barrier does.
pub fn evaluate_declared_at_cut(
    bindings: &dyn Bindings,
    assembly: &crate::uasm::Listing,
    heap: &[Declared],
    entry: &str,
    limits: Limits,
    inputs: &[u32],
    frames: &FrameProtocol,
) -> Result<Fold, Barrier> {
    evaluate_declared_run(
        bindings, assembly, heap, entry, limits, inputs, frames, false, true,
    )
    .1
}

/// A loaded listing and header. Each entry gets independent VM state, but the
/// immutable instructions, extern metadata and analyses belong to this snapshot.
pub struct PreparedProgram<'a> {
    loaded: crate::fold::LoadedProgram,
    replay: Replay,
    inputs: Vec<u32>,
    frames: FrameProtocol<'a>,
}

impl<'a> PreparedProgram<'a> {
    pub fn new(
        bindings: &dyn Bindings,
        assembly: &crate::uasm::Listing,
        heap: &[Declared],
        heap_bytes: usize,
        inputs: &[u32],
        frames: &FrameProtocol<'a>,
    ) -> Result<Self, Barrier> {
        let declarations = &assembly.data.declarations;
        if inputs
            .iter()
            .copied()
            .chain(frames.cells())
            .any(|slot| slot as usize >= declarations.len())
        {
            return Err(Barrier::Invalid("undeclared input or frame slot".into()));
        }
        let mut initial = HashMap::with_capacity(heap.len());
        for declared in heap {
            let parsed = parse(declared).map_err(Barrier::Invalid)?;
            if initial.insert(declared.symbol.as_str(), parsed).is_some() {
                return Err(Barrier::Invalid(format!("duplicate {}", declared.symbol)));
            }
        }
        let loaded = crate::fold::load_program(
            bindings,
            assembly,
            |_, declaration| {
                Ok(initial
                    .remove(declaration.name.as_str())
                    .or_else(|| zero(&declaration.declared_type))
                    .unwrap_or((Value::Null, "System.Object")))
            },
            heap_bytes,
        )?;
        if let Some(name) = initial.keys().next() {
            return Err(Barrier::Invalid(format!("undeclared {name}")));
        }
        // A this slot holds the live program, which a null stand-in would misreport.
        let inputs = inputs
            .iter()
            .copied()
            .chain(declarations.iter().enumerate().filter_map(|(slot, d)| {
                (d.initializer == crate::uasm::DataInitializer::This).then_some(slot as u32)
            }))
            .collect();
        // Frame temporaries outside the stacks can be live between a save and a restore.
        let replay = Replay {
            declarations: Arc::clone(&assembly.data),
            start: Rc::clone(&loaded.heap),
            scratch: frames.stacks.iter().flatten().copied().collect(),
            balance: frames
                .stacks
                .iter()
                .filter_map(|group| group.first().copied())
                .collect(),
            rebuilt: frames.rebuilt.iter().cloned().collect(),
        };
        Ok(Self {
            loaded,
            replay,
            inputs,
            frames: *frames,
        })
    }

    fn run(
        &self,
        entry: &str,
        limits: Limits,
        prefix: bool,
        visits: Option<crate::fold::CutVisits<'_>>,
    ) -> (Option<Stop>, Result<crate::fold::Folded, Barrier>) {
        match crate::fold::evaluate_loaded(
            &self.loaded,
            entry,
            limits,
            &self.inputs,
            &self.frames,
            prefix,
            visits,
        ) {
            Ok((stop, folded)) => (stop, Ok(folded)),
            Err(barrier) => (None, Err(barrier)),
        }
    }

    pub fn evaluate(&self, entry: &str, limits: Limits) -> Result<Fold, Barrier> {
        self.evaluate_prefix(entry, limits, false, false).1
    }

    fn evaluate_prefix(
        &self,
        entry: &str,
        limits: Limits,
        prefix: bool,
        at_cut: bool,
    ) -> (Option<Stop>, Result<Fold, Barrier>) {
        let (stop, folded) = self.run(entry, limits, prefix, None);
        let result =
            folded.and_then(|folded| finish_replay(&self.replay, stop.is_some() || at_cut, folded));
        (stop, result)
    }
}

#[allow(clippy::too_many_arguments)]
fn evaluate_declared_run(
    bindings: &dyn Bindings,
    assembly: &crate::uasm::Listing,
    heap: &[Declared],
    entry: &str,
    limits: Limits,
    inputs: &[u32],
    frames: &FrameProtocol,
    stop_at_barrier: bool,
    at_cut: bool,
) -> (Option<Stop>, Result<Fold, Barrier>) {
    match PreparedProgram::new(bindings, assembly, heap, limits.heap_bytes, inputs, frames) {
        Ok(prepared) => prepared.evaluate_prefix(entry, limits, stop_at_barrier, at_cut),
        Err(barrier) => (None, Err(barrier)),
    }
}

/// Immutable header information shared by every cut of a concrete run.
struct Replay {
    declarations: Arc<crate::uasm::ParsedDataSection>,
    start: Rc<typeudon_fold_core::heap::HeapTemplate>,
    scratch: FxHashSet<u32>,
    rebuilt: HashMap<u32, Rebuilt>,
    balance: FxHashSet<u32>,
}

impl Replay {
    /// The recorded calls with each operand named and rendered as its header slot would spell it.
    fn calls(&self, effects: &[crate::fold::Effect]) -> Result<Vec<ReplayedCall>, Barrier> {
        self.calls_in(effects, &mut ReplayStorage::unlimited())
    }

    fn calls_in(
        &self,
        effects: &[crate::fold::Effect],
        storage: &mut ReplayStorage,
    ) -> Result<Vec<ReplayedCall>, Barrier> {
        let mut calls = storage.vector(effects.len())?;
        for effect in effects {
            let mut operands = storage.vector(effect.operands.len())?;
            for (slot, value) in &effect.operands {
                let declaration = self
                    .declarations
                    .declarations
                    .get(*slot as usize)
                    .ok_or_else(|| {
                        Barrier::Fault("a recorded call has an undeclared operand".into())
                    })?;
                let ty = declaration.declared_type.as_str();
                let Some(text) = storage.render(ty, value)? else {
                    return storage.fault(format_args!(
                        "{} holds a value with no header form",
                        declaration.name
                    ));
                };
                operands.push(storage.write(&declaration.name, ty, text)?);
            }
            calls.push(ReplayedCall {
                signature: storage.text(&effect.signature)?,
                operands,
            });
        }
        Ok(calls)
    }

    fn writes(
        &self,
        heap: &typeudon_fold_core::Heap,
        written_inputs: &FxHashSet<u32>,
        resumed: bool,
    ) -> Result<Replayed, Barrier> {
        self.writes_in(
            heap,
            written_inputs,
            resumed,
            &mut ReplayStorage::unlimited(),
        )
    }

    fn writes_in(
        &self,
        heap: &typeudon_fold_core::Heap,
        written_inputs: &FxHashSet<u32>,
        resumed: bool,
        storage: &mut ReplayStorage,
    ) -> Result<Replayed, Barrier> {
        let mut writes = Vec::new();
        let mut boxed = Vec::new();
        let mut nulls = Vec::new();
        let mut cultures = Vec::new();
        let mut roots: Vec<(u32, &str, &str)> = Vec::new();
        let mut strings: Vec<(&str, u32, Value, &str)> = Vec::new();
        let mut string_aliases: Vec<(String, String)> = Vec::new();
        // Slots arrive in declaration order; the string-alias pass can query sorted
        // sparse rows without keeping a second heap-sized table.
        let mut replayed = Vec::new();
        let mut changed_slots = Vec::new();
        // Why compared with the header name of the held value: a slot that holds an integer under
        // another declared type than that integer's own is an enum (or an Object slot, which
        // holds no more than what was boxed into it).
        let object = header_name("System.Object");
        let enum_free = std::cell::LazyCell::new(|| {
            (0..heap.len()).all(|slot| {
                heap.try_get(slot).is_none_or(|held| {
                    let held_name = header_name(held.declared_type.name.as_ref());
                    !is_exact_integer(&held.value)
                        || held_name == object
                        || held_name == scalar_type(&held.value)
                })
            })
        });
        for (slot, declaration) in self.declarations.declarations.iter().enumerate() {
            let slot = slot as u32;
            let initial = self
                .start
                .initial()
                .get_ref(slot)
                .expect("initialized declaration");
            let before = &initial.value;
            let Ok(held) = heap.get_ref(slot) else {
                return storage.invalid(format_args!("lost {}", declaration.name));
            };
            let after = &held.value;
            // An input's header value is only a default, so overwriting it with an
            // equal value still has to be replayed.
            let is_array = matches!(after, Value::Array(_));
            let retyped = !is_array && held.declared_type.name != initial.declared_type.name;
            let changed = retyped
                || written_inputs.contains(&slot)
                || match (before, after) {
                    // Only a constant array (`constant_array`) starts as an array, and no
                    // instruction writes one. Why not by identity: each run holds its own copy.
                    (Value::Array(_), Value::Array(_)) => false,
                    // Why bits where there are some: `-0.0 == 0.0`, so the derived comparison
                    // would drop a change of sign.
                    _ => match (state_bits(before), state_bits(after)) {
                        (Some(before), Some(after)) => before != after,
                        _ => before != after,
                    },
                };
            if !changed {
                continue;
            }
            storage.push(&mut changed_slots, slot)?;
            let after = after.clone();
            // A cut inside the entry leaves its frames in use: the code that resumes reads them.
            if self.scratch.contains(&slot) && !resumed {
                // The first slot of a group is its depth: scratch space above the
                // initial depth is dead only once the entry has unwound to it.
                if self.balance.contains(&slot) {
                    return storage.fault(format_args!(
                        "{} was not restored by the entry",
                        declaration.name
                    ));
                }
                continue;
            }
            match self.rebuilt.get(&slot) {
                Some(Rebuilt::Flag) => continue,
                Some(_) if !resumed => continue,
                _ => {}
            }
            let ty = declaration.declared_type.as_str();
            if !retyped && matches!(after, Value::Null) {
                let row = (storage.text(&declaration.name)?, storage.text(ty)?);
                storage.push(&mut nulls, row)?;
                continue;
            }
            if is_array {
                storage.push(&mut roots, (slot, declaration.name.as_str(), ty))?;
                continue;
            }
            if matches!(after, Value::CultureInfo) {
                let symbol = storage.text(&declaration.name)?;
                storage.push(&mut cultures, symbol)?;
                continue;
            }
            // Why only an Object slot: the replay copies a constant of the held type into the
            // slot, which an Object slot accepts and a slot of any other declared type does not.
            let object_slot = ty == "SystemObject";
            let form = if !retyped && let Some(text) = header_text(ty, &after) {
                Some((ty, text))
            } else if object_slot && let Some(Rebuilt::Boxed(source)) = self.rebuilt.get(&slot) {
                header_text(source, &after).map(|text| (source.as_str(), text))
            } else if object_slot {
                // Why the held type is checked: an enum is an I32 value too, and a constant
                // of the plain number type would box as another type.
                let held = heap
                    .get_ref(slot)
                    .ok()
                    .and_then(|held| header_name(held.declared_type.name.as_ref()));
                scalar_type(&after)
                    .filter(|scalar_ty| {
                        // Why an integer is replayed only when the heap holds no enum: the slot keeps
                        // `SystemObject` as its type, which does not tell a number from an enum, and
                        // a program none of whose slots holds an enum has no enum to box.
                        held == Some(*scalar_ty)
                            || (!retyped && (!is_exact_integer(&after) || *enum_free))
                    })
                    .and_then(|ty| header_text(ty, &after).map(|text| (ty, text)))
            } else {
                None
            };
            let boxed_slot = !retyped && object_slot;
            let Some((write_ty, text)) = form else {
                if retyped {
                    return storage.fault(format_args!(
                        "{} changed its heap type to one a header cannot replay",
                        declaration.name
                    ));
                }
                return storage.fault(format_args!(
                    "{} holds a value with no header form",
                    declaration.name
                ));
            };
            // Why not the empty string: every empty string is the one runtime instance, so there
            // is no sharing to keep.
            if let Value::String(text) = &after
                && !text.is_empty()
            {
                // A second slot holding the same string is replayed by copying the first, which
                // keeps the replay short. Why only a copy and never a fault where the copy is not
                // the instruction the program ran (a boxed slot would be retyped, a slot of another
                // declared type): the compiled program has no way to tell two strings of the same
                // text apart, because `===` compares text and the only reference comparison it
                // emits is against null, so that slot spells the text itself.
                let owner = strings
                    .iter()
                    .find(|(_, _, other, _)| matches!(other, Value::String(o) if o.ptr_eq(text)));
                storage.push(&mut replayed, slot)?;
                match owner {
                    Some((owner, _, _, owner_ty))
                        if !boxed_slot
                            && *owner_ty == ty
                            && !boxed.iter().any(|write: &Write| write.symbol == *owner) =>
                    {
                        let alias = (storage.text(owner)?, storage.text(&declaration.name)?);
                        storage.push(&mut string_aliases, alias)?;
                        continue;
                    }
                    Some(_) => {}
                    None => storage.push(
                        &mut strings,
                        (declaration.name.as_str(), slot, after.clone(), ty),
                    )?,
                }
            }
            let text = storage.materialize(text)?.expect("admitted replay text");
            let write = storage.write(&declaration.name, write_ty, text)?;
            if boxed_slot {
                storage.push(&mut boxed, write)?;
            } else {
                storage.push(&mut writes, write)?;
            }
        }
        // A slot the run left unchanged still holds its header string, so the replayed slot
        // that shares it copies from that slot instead of spelling the text again.
        // Slots whose declared type spells a string. Copying into or out of a slot of another
        // declared type is not the same instruction.
        let mut from_unchanged = Vec::new();
        for (name, slot, value, _) in &strings {
            let mut source = None;
            for other in 0..heap.len() {
                if other == *slot || replayed.binary_search(&other).is_ok() {
                    continue;
                }
                let Ok(Value::String(other_value)) = heap.get_value(other) else {
                    continue;
                };
                if !matches!(value, Value::String(text) if other_value.ptr_eq(text)) {
                    continue;
                }
                let Some(declaration) = self.declarations.declarations.get(other as usize) else {
                    source = None;
                    break;
                };
                if changed_slots.binary_search(&other).is_ok()
                    || declaration.declared_type != "SystemString"
                {
                    source = None;
                    break;
                }
                source.get_or_insert(declaration.name.as_str());
            }
            if let Some(source) = source
                && !boxed.iter().any(|write| write.symbol == *name)
            {
                let alias = (storage.text(source)?, storage.text(name)?);
                storage.push(&mut from_unchanged, alias)?;
            }
        }
        storage.drop_work(strings);
        storage.drop_work(replayed);
        storage.drop_work(changed_slots);
        writes.retain(|write| {
            let replaced = from_unchanged
                .iter()
                .any(|(_, target)| *target == write.symbol);
            if replaced {
                storage.discard_write(write);
            }
            !replaced
        });
        storage.append(&mut from_unchanged, string_aliases)?;
        let (arrays, mut aliases) = array_writes(heap, &roots, storage)?;
        storage.drop_work(roots);
        storage.append(&mut aliases, from_unchanged)?;
        Ok(Replayed {
            writes,
            boxed,
            nulls,
            cultures,
            arrays: (arrays, aliases),
        })
    }
}

/// Why small: each element costs a constant and a store in the emitted program.
const MAX_ARRAY_ELEMENTS: usize = 1 << 12;

fn is_exact_integer(value: &Value) -> bool {
    UdonType::of(value).is_some_and(|row| row.exact_integer)
}

/// The header spelling of a type `Array::element_type` names, for the types a replayed array
/// holds: primitives the header spells, strings and references.
fn header_name(core: &str) -> Option<&'static str> {
    if core == "System.Object" {
        return Some("SystemObject");
    }
    UdonType::of_core(core)
        .filter(|row| row.write.is_some() && matches!(row.class, Class::Primitive | Class::Text))
        .map(|row| row.udon)
}

/// The type and header text of a number, flag or string held by an array of references.
fn scalar_type(value: &Value) -> Option<&'static str> {
    round_tripping_scalar(value).map(|row| row.udon)
}

/// The arrays reachable from the changed slots that hold one, each once, with the slot that
/// stands for it. Every array is new to the run (a header cannot spell one), so what it holds is
/// all there is to replay. `roots` are the changed slots in declaration order.
fn array_writes(
    heap: &typeudon_fold_core::Heap,
    roots: &[(u32, &str, &str)],
    storage: &mut ReplayStorage,
) -> Result<ArrayWrites, Barrier> {
    use typeudon_fold_core::containers::Array;
    let mut nodes: Vec<ArrayWrite> = Vec::new();
    let mut found: Vec<Array> = Vec::new();
    let mut aliases = Vec::new();
    let mut total = 0usize;
    // The declared type of each node's slot; a temporary slot is declared as what it holds.
    let mut declared: Vec<&str> = Vec::new();
    for &(slot, name, slot_type) in roots {
        let Ok(Value::Array(array)) = heap.get_value(slot) else {
            continue;
        };
        if let Some(index) = found.iter().position(|seen| seen.same_values(&array)) {
            let alias = (storage.text(&nodes[index].symbol)?, storage.text(name)?);
            storage.push(&mut aliases, alias)?;
            continue;
        }
        // Why a temporary of the array's own type when the slot is declared as another: a slot
        // shared by arrays of several types (a covariant `Object[]` slot) can hold an array of a
        // narrower type, which no constructor result may be stored into, so the replay builds the
        // array in a slot of its own type and copies it, as the program did.
        let held = header_name(&array.element_type).map(|element| format!("{element}Array"));
        let own_slot = held.as_deref().is_none_or(|held| held == slot_type);
        storage.push(&mut found, array)?;
        if own_slot {
            storage.push(&mut declared, slot_type)?;
            let symbol = storage.text(name)?;
            storage.push(
                &mut nodes,
                ArrayWrite {
                    symbol,
                    temporary: false,
                    ty: String::new(),
                    element_ty: String::new(),
                    elements: Vec::new(),
                },
            )?;
        } else {
            storage.push(&mut declared, "")?;
            let symbol =
                storage.formatted(format_args!("__fold_array_slot_{}", found.len() - 1))?;
            let alias = (storage.text(&symbol)?, storage.text(name)?);
            storage.push(&mut aliases, alias)?;
            storage.push(
                &mut nodes,
                ArrayWrite {
                    symbol,
                    temporary: true,
                    ty: String::new(),
                    element_ty: String::new(),
                    elements: Vec::new(),
                },
            )?;
        }
    }
    let mut next = 0;
    while next < found.len() {
        let array = found[next].clone();
        // Borrow the symbol when reporting a failure; no work copy of the name needed.
        let Some(element_ty) = header_name(&array.element_type) else {
            return storage.fault(format_args!(
                "{} holds an array whose element type has no header form",
                nodes[next].symbol
            ));
        };
        total += array.len();
        if total > MAX_ARRAY_ELEMENTS {
            return storage.fault(format_args!(
                "{} holds more array elements than a replay carries",
                nodes[next].symbol
            ));
        }
        let mut elements = storage.vector(array.len())?;
        for value in array.values() {
            elements.push(match (&value, element_ty) {
                (Value::Null, _) => ArrayElement::Default,
                (Value::Array(child), "SystemObject") => {
                    let index = match found.iter().position(|seen| seen.same_values(child)) {
                        Some(index) => index,
                        None => {
                            storage.push(&mut found, child.clone())?;
                            storage.push(&mut declared, "")?;
                            let symbol = storage
                                .formatted(format_args!("__fold_array_slot_{}", found.len() - 1))?;
                            storage.push(
                                &mut nodes,
                                ArrayWrite {
                                    symbol,
                                    temporary: true,
                                    ty: String::new(),
                                    element_ty: String::new(),
                                    elements: Vec::new(),
                                },
                            )?;
                            found.len() - 1
                        }
                    };
                    ArrayElement::Array(index)
                }
                (_, "SystemObject") => {
                    let Some(ty) = scalar_type(&value) else {
                        return storage.fault(format_args!(
                            "{} holds an element with no header form",
                            nodes[next].symbol
                        ));
                    };
                    let Some(text) = storage.render(ty, &value)? else {
                        return storage.fault(format_args!(
                            "{} holds an element with no header form",
                            nodes[next].symbol
                        ));
                    };
                    ArrayElement::Scalar(storage.write("", ty, text)?)
                }
                _ => {
                    let Some(text) = storage.render(element_ty, &value)? else {
                        return storage.fault(format_args!(
                            "{} holds an element with no header form",
                            nodes[next].symbol
                        ));
                    };
                    ArrayElement::Scalar(storage.write("", element_ty, text)?)
                }
            });
        }
        let ty = storage.formatted(format_args!("{element_ty}Array"))?;
        if !declared[next].is_empty() && declared[next] != ty {
            return storage.fault(format_args!(
                "{} holds an array of a type other than its slot's",
                nodes[next].symbol
            ));
        }
        nodes[next].ty = ty;
        nodes[next].element_ty = storage.text(element_ty)?;
        nodes[next].elements = elements;
        next += 1;
    }
    storage.drop_work(found);
    storage.drop_work(declared);
    Ok((nodes, aliases))
}

/// One candidate's first arrival and header-replay result, in caller order.
#[derive(Debug)]
pub struct Cut {
    pub steps: u64,
    pub fold: Result<Fold, Barrier>,
}

/// Optional replay text is bounded independently of the normal VM fuel.
struct CutRecorder<'a> {
    replay: &'a Replay,
    cuts: HashMap<usize, Cut>,
    retained: RetainedCuts,
}
impl<'a> CutRecorder<'a> {
    fn new(declared: &'a PreparedProgram<'a>) -> Self {
        Self {
            replay: &declared.replay,
            cuts: HashMap::new(),
            retained: RetainedCuts::default(),
        }
    }

    fn observe(&mut self, ordinal: usize, state: crate::fold::CutState<'_>) -> bool {
        if !state.empty_stack {
            return false;
        }
        let Some(mut storage) = self.retained.begin() else {
            return false;
        };
        let fold = self
            .replay
            .writes_in(state.heap, state.written_inputs, true, &mut storage)
            .and_then(|replayed| {
                let (arrays, array_aliases) = replayed.arrays;
                Ok(Fold {
                    steps: state.steps,
                    writes: replayed.writes,
                    boxed: replayed.boxed,
                    nulls: replayed.nulls,
                    cultures: replayed.cultures,
                    arrays,
                    array_aliases,
                    effects: self.replay.calls_in(state.effects, &mut storage)?,
                })
            });
        if !self.retained.commit(storage, &fold) {
            return false;
        }
        self.cuts.insert(
            ordinal,
            Cut {
                steps: state.steps,
                fold,
            },
        );
        true
    }
}

impl PreparedProgram<'_> {
    pub fn evaluate_cuts(
        &self,
        entry: &str,
        limits: Limits,
        ordinals: &[usize],
    ) -> Option<Vec<Cut>> {
        if !self.frames.return_addresses.is_empty() || ordinals.is_empty() || ordinals.len() > 16 {
            return None;
        }
        let mut recorder = CutRecorder::new(self);
        let mut observe =
            |ordinal, state: crate::fold::CutState<'_>| recorder.observe(ordinal, state);
        let _ = self.run(
            entry,
            limits,
            true,
            Some(crate::fold::CutVisits {
                ordinals,
                finish_at_last: true,
                observe: &mut observe,
            }),
        );
        ordinals
            .iter()
            .map(|ordinal| recorder.cuts.remove(ordinal))
            .collect()
    }
}

impl PreparedProgram<'_> {
    pub fn evaluate_prefix_with_cuts(
        &self,
        entry: &str,
        limits: Limits,
        ordinals: &[usize],
    ) -> (Option<Stop>, Result<Fold, Barrier>, HashMap<usize, Cut>) {
        let mut recorder = CutRecorder::new(self);
        let mut observe = |ordinal, state: crate::fold::CutState<'_>| {
            // Avoid expensive speculative replay rendering for cheap prefixes.
            // Omitted candidates retain the existing fallback.
            state.steps < 1024 || recorder.observe(ordinal, state)
        };
        let visits = (!ordinals.is_empty()
            && ordinals.len() <= 16
            && self.frames.return_addresses.is_empty())
        .then_some(crate::fold::CutVisits {
            ordinals,
            finish_at_last: false,
            observe: &mut observe,
        });
        let (stop, folded) = self.run(entry, limits, true, visits);
        let result = folded.and_then(|folded| finish_replay(&self.replay, stop.is_some(), folded));
        (stop, result, recorder.cuts)
    }
}

fn finish_replay(
    replay: &Replay,
    // Whether the run ended inside the entry, so the code that resumes still reads its frames.
    resumed: bool,
    folded: crate::fold::Folded,
) -> Result<Fold, Barrier> {
    replay.finish(folded, resumed)
}

impl Replay {
    /// The replay of `folded`.
    fn finish(&self, folded: crate::fold::Folded, resumed: bool) -> Result<Fold, Barrier> {
        let replay = self;
        let Replayed {
            writes,
            boxed,
            nulls,
            cultures,
            arrays: (arrays, array_aliases),
        } = replay.writes(&folded.heap, &folded.written_inputs, resumed)?;
        let effects = replay.calls(&folded.effects)?;
        Ok(Fold {
            steps: folded.steps,
            writes,
            boxed,
            nulls,
            cultures,
            arrays,
            array_aliases,
            effects,
        })
    }
}
