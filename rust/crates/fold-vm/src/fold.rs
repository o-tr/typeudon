//! Runs one entry of an emitted program to completion under an instruction
//! budget, so that a compiler can replace the entry with its result.
//!
//! The program runs on this VM, against a
//! registry that holds only the externs the host binds as pure and foldable, exact for the
//! operands at hand, or local to the run.
//! Anything else the entry reaches is a [`Barrier`]: the caller keeps the
//! original code, which then behaves as it always did. Running out of fuel is
//! a barrier too, so loops and recursion over constants need no pattern
//! matching: a program that finishes within the budget is folded, one that
//! does not is left alone.
use crate::abi::OperandLayout;
use crate::bridge::{Context, ManagedAdapter};
use crate::machine::Step;
use crate::managed::{ExternHost, Machine, ManagedError};
use crate::registry::{Entry, Handler, Purity, Registry};
use std::collections::HashMap;
use typeudon_fold_core::udon_type::{Class, UdonType, round_tripping_scalar};
use typeudon_fold_core::{Error, ErrorKind, Heap, UStr, Value};

/// When an extern whose result is not always the same on every runtime may still run: only for the
/// operands that make the call exact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exactness {
    /// Never: the call is a barrier unless it is `foldable` outright.
    Never,
    /// Unless an operand is a NaN (its payload and sign are not portable).
    NotNan,
    /// Only for `Double` operands that are whole numbers within the `Int32` range.
    IntegralInRange,
    /// Only for `Double` operands that are whole numbers within the `Int64` range.
    IntegralInInt64Range,
    /// Only for `Math.Pow` of two with an integer exponent from -1022 to 1023, or of ten with an
    /// integer exponent from 0 to 22: every implementation returns the one exact double.
    ExactPower,
}

/// What the evaluator needs to know about one extern signature, supplied by the extern host.
pub struct Binding {
    pub purity: Purity,
    /// The result follows from the language or public documentation, for every operand.
    pub foldable: bool,
    pub exact_when: Exactness,
    /// The call only touches state this run created, such as an array it allocated, so it may run
    /// although its purity is not `Pure`.
    pub run_local: bool,
    pub run: Run,
}

/// A value-level function of the arguments, for an operation that touches no state.
pub type Compute = std::rc::Rc<dyn Fn(&[Value]) -> Option<Value>>;

/// How the evaluator runs a bound extern.
pub enum Run {
    /// A handler over the heap, registered like any extern.
    Entry(Entry<Context<()>>),
    /// Reads `arguments` operand slots, writes its result to the slot after them, and so needs
    /// no handler of its own. `None` from the function stops the run.
    Compute { arguments: usize, compute: Compute },
}

/// The externs a fold may run. An unbound signature stops the fold; the extern host
/// (`fold-externs`) implements this over its declarations.
pub trait Bindings {
    fn bind(&self, signature: &str) -> Option<Binding>;

    /// Operand-cell layout, independent of whether the host can execute the call.
    /// A host may explicitly describe a mutating call with unchanged input cells.
    fn operand_layout(&self, signature: &str) -> Option<OperandLayout> {
        if self.replayable_arguments(signature).is_some() {
            return Some(OperandLayout::InputsOnly);
        }
        let binding = self.bind(signature)?;
        if matches!(binding.run, Run::Compute { .. }) {
            return Some(OperandLayout::ResultLast);
        }
        binding
            .purity
            .leaves_state_intact()
            .then(|| OperandLayout::from_read_only_abi(signature))?
    }

    /// The operation from the host's authenticated declaration, when its
    /// implementation has the declared arithmetic semantics. Custom hosts
    /// need not opt in to symbolic evaluation.
    fn affine_operation(&self, _signature: &str) -> Option<crate::AffineOperation> {
        None
    }

    /// The operand count of an extern that returns nothing and whose only effect is output the
    /// host can repeat in the same order: no later instruction of the entry can observe it.
    /// The run records each call with its operand values instead of stopping at it, and the
    /// caller replays the calls.
    fn replayable_arguments(&self, _signature: &str) -> Option<usize> {
        None
    }
}

/// What an evaluation may spend.
#[derive(Clone, Copy, Debug)]
pub struct Limits<'a> {
    /// Instructions the entry may execute before the run is abandoned.
    pub fuel: u64,
    /// Maximum charged live bytes in this evaluation’s heap.
    pub heap_bytes: usize,
    /// Where the run records the instructions it executed, also when it ends in a barrier, so a
    /// caller that starts several runs can charge them to one budget.
    pub spent: Option<&'a std::cell::Cell<u64>>,
    /// Successful VM instructions actually executed, excluding
    /// a remainder of fuel proven to be exhausted without executing it.
    pub actual_steps: Option<&'a std::cell::Cell<u64>>,
    /// Where the run records which instructions it reached, by position among the program's
    /// instructions in address order, also when it ends in a barrier. A caller that cuts the
    /// program at an instruction learns from it which cuts the run can arrive at.
    pub executed: Option<&'a std::cell::RefCell<Vec<bool>>>,
}

impl<'a> Limits<'a> {
    pub const fn new(fuel: u64) -> Self {
        Self {
            fuel,
            heap_bytes: typeudon_fold_core::limits::MAX_HEAP_BYTES,
            spent: None,
            actual_steps: None,
            executed: None,
        }
    }
}

/// Why a call to an extern stops the evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExternBarrier {
    /// The fold VM has no operation for the signature.
    Unbound,
    /// The operation reads or changes state outside its arguments.
    Impure,
    /// The result may differ between the editor and the player.
    NotFoldable,
}

/// Why an entry cannot be replaced by its result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Barrier {
    /// The entry did not finish within [`Limits::fuel`].
    Fuel,
    /// The entry came back to a state it had been in, so it never ends; found before the fuel
    /// ran out.
    Diverges,
    /// No direct control-flow path can complete or reach an extern that permits prefix folding.
    /// It may still fault rather than diverge; either way there is no foldable result.
    NoFoldableExit,
    /// The entry reaches an extern that must run at run time. A static pass
    /// names one such extern even when another stop comes first at run time.
    Extern {
        signature: String,
        reason: ExternBarrier,
    },
    /// The entry reads a slot that is set from outside the program, such as a
    /// serialized field.
    Input(String),
    /// The VM stopped the entry (an operation failed, a type did not match).
    /// The original program is kept rather than assuming a result.
    Fault(String),
    /// The compiler host refused further resource use; no target exception is inferred.
    ResourceLimit(String),
    /// The program or its initial values could not be loaded.
    Invalid(String),
}

/// The state an entry leaves behind.
pub struct Folded {
    pub heap: Heap,
    /// Heap indexes of the inputs the entry overwrote (and so may read back).
    pub written_inputs: rustc_hash::FxHashSet<u32>,
    /// The calls of replayable externs the entry made, in order.
    pub(crate) effects: Vec<Effect>,
    /// Instructions the entry executed.
    pub steps: u64,
}

/// Dispatch metadata of the gate for one loaded program.
enum ExternAction {
    Blocked(ExternBarrier),
    Compute(Compute, usize),
    Conditional(Exactness, usize),
    /// Recorded with its operand values and replayed by the caller.
    Replay(usize),
    Registered,
}

/// One call of a replayable extern: its signature and the operands it was given, by heap index.
#[derive(Clone, Debug)]
pub(crate) struct Effect {
    pub signature: String,
    pub operands: Vec<(u32, Value)>,
}

/// How many calls a run records before it treats the next as a barrier, so that the replay stays
/// shorter than the run it replaces.
const MAX_EFFECTS: usize = 256;

pub(crate) struct ExternMetadata {
    original: UStr,
    name: String,
    layout: Option<OperandLayout>,
    action: ExternAction,
    /// The registry's argument count and handler, looked up on the first call so the run loop
    /// does not hash the signature on every call.
    handler: std::sync::OnceLock<Option<(usize, Handler<Context<()>>)>>,
}

#[derive(Default)]
pub(crate) struct ExternNames {
    first: u32,
    entries: Vec<ExternMetadata>,
}

pub(crate) enum ResolvedExtern<'a> {
    Known(&'a ExternMetadata),
    Other(String),
}

impl ResolvedExtern<'_> {
    fn name(&self) -> &str {
        match self {
            Self::Known(entry) => &entry.name,
            Self::Other(name) => name,
        }
    }

    pub(crate) fn returns_value(&self) -> bool {
        match self {
            Self::Known(entry) => entry.layout.is_some_and(OperandLayout::returns),
            Self::Other(_) => false,
        }
    }
}

impl ExternNames {
    fn at(&self, operand: u32) -> Option<&ExternMetadata> {
        self.entries.get(operand.checked_sub(self.first)? as usize)
    }

    fn by_name(&self, name: &str) -> Option<&ExternMetadata> {
        self.entries
            .binary_search_by(|entry| entry.name.as_str().cmp(name))
            .ok()
            .map(|index| &self.entries[index])
    }

    pub(crate) fn resolve(&self, heap: &Heap, operand: u32) -> Option<ResolvedExtern<'_>> {
        let slot = heap.get_ref(operand).ok()?;
        let Value::String(text) = &slot.value else {
            return None;
        };
        if !slot.declared_type.opaque
            && let Some(entry) = self.at(operand)
            && text.ptr_eq(&entry.original)
        {
            return Some(ResolvedExtern::Known(entry));
        }
        // A host can overwrite a name slot. Preserve the original dynamic lookup,
        // including a name moved from a different slot or an unrecognized name.
        let name = text.to_rust_string()?;
        Some(match self.by_name(&name) {
            Some(entry) => ResolvedExtern::Known(entry),
            None => ResolvedExtern::Other(name),
        })
    }
}

/// Blocks externs the host did not admit and remembers which one stopped the run.
struct Gate<'a> {
    extern_names: &'a ExternNames,
    adapter: ManagedAdapter<()>,
    hit: Option<Barrier>,
    /// The extern that set `hit` had already run, so the heap is not as it was before the call.
    hit_after_run: bool,
    affine: HashMap<u32, crate::affine_loop::Operation>,
    effects: Vec<Effect>,
}

impl Gate<'_> {
    /// Runs the registered handler of `entry`, found by name only the first time.
    fn run_registered(
        &mut self,
        entry: &ExternMetadata,
        heap: &mut Heap,
        stack: &[u32],
    ) -> Result<usize, Error> {
        let (count, handler) = (*entry
            .handler
            .get_or_init(|| self.adapter.registry.resolve(&entry.name)))
        .ok_or_else(|| format!("unregistered extern: {:?}", entry.name))?;
        self.adapter
            .execute_resolved_uncommitted(count, handler, heap, stack)
    }

    /// Records the call instead of running it. An operand that is not an immutable scalar
    /// (an array or object a later instruction could change) or a call past the limit is a
    /// barrier like any extern the fold may not run.
    fn record_effect(
        &mut self,
        name: &str,
        count: usize,
        heap: &Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let operands = stack
            .len()
            .checked_sub(count)
            .and_then(|start| stack.get(start..))
            .and_then(|slots| {
                slots
                    .iter()
                    .map(|&slot| {
                        let value = heap.get_value(slot).ok()?;
                        round_tripping_scalar(&value)
                            .is_some()
                            .then_some((slot, value))
                    })
                    .collect::<Option<Vec<_>>>()
            });
        match operands {
            Some(operands) if self.effects.len() < MAX_EFFECTS => {
                stack.truncate(stack.len() - count);
                self.effects.push(Effect {
                    signature: name.to_owned(),
                    operands,
                });
                Ok(())
            }
            _ => {
                self.hit = Some(Barrier::Extern {
                    signature: name.to_owned(),
                    reason: ExternBarrier::Impure,
                });
                Err("extern is a barrier".into())
            }
        }
    }

    /// Unlike normal dispatch, a symbolic proof requires the original private
    /// slot and string identity, not a dynamically resolved signature.
    fn affine_operation(&self, heap: &Heap, slot: u32) -> Option<crate::affine_loop::Operation> {
        let operation = *self.affine.get(&slot)?;
        let original = &self.extern_names.at(slot)?.original;
        let held = heap.get_ref(slot).ok()?;
        (!held.declared_type.opaque
            && matches!(&held.value, Value::String(text) if text.ptr_eq(original)))
        .then_some(operation)
    }
}

/// Whether `value` is a NaN.
// A NaN is refused rather than folded: its payload and sign are not specified by the language, so a
// folded NaN could differ from the one the program computes at run time.
fn is_nan(value: &Value) -> bool {
    matches!(value, Value::F64(v) if v.is_nan()) || matches!(value, Value::F32(v) if v.is_nan())
}

/// Most scalar externs take at most four arguments. Retain the operand
/// snapshots through the call, including reference lifetimes, without
/// allocating for common arities.
enum OperandValues {
    Inline { values: [Value; 4], len: usize },
    Heap(Vec<Value>),
}

impl OperandValues {
    fn new(capacity: usize) -> Self {
        if capacity <= 4 {
            Self::Inline {
                values: [const { Value::Null }; 4],
                len: 0,
            }
        } else {
            Self::Heap(Vec::with_capacity(capacity))
        }
    }

    fn push(&mut self, value: Value) {
        match self {
            Self::Inline { values, len } => {
                values[*len] = value;
                *len += 1;
            }
            Self::Heap(values) => values.push(value),
        }
    }

    fn as_slice(&self) -> &[Value] {
        match self {
            Self::Inline { values, len } => &values[..*len],
            Self::Heap(values) => values,
        }
    }
}

/// Whether the operands already make the call exact.
fn exact_operands(rule: Exactness, arguments: &[Value]) -> bool {
    match rule {
        Exactness::Never => false,
        Exactness::NotNan => !arguments.iter().any(is_nan),
        Exactness::ExactPower => matches!(
            arguments,
            [Value::F64(x), Value::F64(y)]
                if y.fract() == 0.0
                    && ((*x == 2.0 && (-1022.0..=1023.0).contains(y))
                        || (*x == 10.0 && (0.0..=22.0).contains(y)))
        ),
        Exactness::IntegralInInt64Range => arguments.iter().all(|value| match value {
            Value::F64(v) => {
                v.fract() == 0.0 && *v >= -9223372036854775808.0 && *v < 9223372036854775808.0
            }
            _ => false,
        }),
        Exactness::IntegralInRange => arguments.iter().all(|value| match value {
            Value::F64(v) => v.fract() == 0.0 && *v >= i32::MIN as f64 && *v <= i32::MAX as f64,
            _ => false,
        }),
    }
}

impl ExternHost for Gate<'_> {
    type Error = Error;
    fn execute(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let Some(resolved) = self.extern_names.resolve(heap, operand) else {
            return self.adapter.execute(operand, heap, stack);
        };
        let name = resolved.name();
        let (rule, count, entry) = match &resolved {
            ResolvedExtern::Known(entry) => match &entry.action {
                ExternAction::Blocked(reason) => {
                    self.hit = Some(Barrier::Extern {
                        signature: name.to_owned(),
                        reason: *reason,
                    });
                    return Err("extern is a barrier".into());
                }
                ExternAction::Compute(compute, count) => {
                    return run_compute(compute, *count, heap, stack);
                }
                ExternAction::Conditional(rule, count) => (*rule, *count, *entry),
                ExternAction::Replay(count) => {
                    return self.record_effect(name, *count, heap, stack);
                }
                ExternAction::Registered => {
                    let start = self.run_registered(entry, heap, stack)?;
                    stack.truncate(start);
                    return Ok(());
                }
            },
            ResolvedExtern::Other(_) => return self.adapter.execute_named(name, heap, stack),
        };
        let start = stack.len().saturating_sub(count);
        let (&result, arguments) = stack[start..].split_last().ok_or("stack underflow")?;
        let mut operands = OperandValues::new(arguments.len());
        for &slot in arguments {
            if let Ok(value) = heap.get_value(slot) {
                operands.push(value);
            }
        }
        let inexact = operands.as_slice().len() != arguments.len()
            || !exact_operands(rule, operands.as_slice());
        // Even an inexact call runs before it is rejected, as before. Do not
        // commit the stack consumption until the result also passes the gate.
        let start = self.run_registered(entry, heap, stack)?;
        let produced_nan = heap.get_ref(result).is_ok_and(|held| is_nan(&held.value));
        if inexact || produced_nan {
            self.hit_after_run = true;
            self.hit = Some(Barrier::Extern {
                signature: name.to_owned(),
                reason: ExternBarrier::NotFoldable,
            });
            return Err("operands make the result platform dependent".into());
        }
        stack.truncate(start);
        Ok(())
    }

    fn execute_with_stack_rollback(
        &mut self,
        operand: u32,
        heap: &mut Heap,
        stack: &mut Vec<u32>,
    ) -> Result<(), Self::Error> {
        self.execute(operand, heap, stack)
    }
}

fn run_compute(
    compute: &Compute,
    count: usize,
    heap: &mut Heap,
    stack: &mut Vec<u32>,
) -> Result<(), Error> {
    let start = stack.len().checked_sub(count).ok_or("stack underflow")?;
    let (result, arguments) = stack[start..].split_last().ok_or("stack underflow")?;
    let mut operands = OperandValues::new(arguments.len());
    for &slot in arguments {
        operands.push(heap.get_value(slot)?);
    }
    let value =
        compute(operands.as_slice()).ok_or("the operation has no result for these operands")?;
    let ty = heap.get_ref(*result)?.declared_type.clone();
    heap.set(*result, value, ty)?;
    stack.truncate(start);
    Ok(())
}

/// Where a run stopped at an extern the fold may not run, with the state it left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stop {
    /// The extern that stopped the run.
    pub signature: String,
    /// Address of the first instruction of the pushes that make up the call's operands, where the
    /// original code resumes.
    pub resume: u32,
    /// Position of that instruction among the program's instructions in address order.
    pub resume_ordinal: usize,
    /// Operands pushed for the call.
    pub operands: usize,
}

/// Borrow the live state at an instruction's first arrival. No guest heap
/// or mutable reference escapes the observer.
pub(crate) struct CutState<'a> {
    pub heap: &'a Heap,
    pub written_inputs: &'a rustc_hash::FxHashSet<u32>,
    pub effects: &'a [Effect],
    pub steps: u64,
    pub empty_stack: bool,
}

pub(crate) struct CutVisits<'a> {
    pub ordinals: &'a [usize],
    /// A dedicated cut run stops at the last cut or failed observation.
    /// An initial prefix run merely collects optional evidence and continues.
    pub finish_at_last: bool,
    pub observe: &'a mut dyn FnMut(usize, CutState<'_>) -> bool,
}

type VisitInstruction<'a> =
    dyn FnMut(&Machine, u64, &rustc_hash::FxHashSet<u32>, &[Effect]) -> bool + 'a;

/// Immutable program and dispatch data for independent executions of a header.
pub(crate) struct LoadedProgram {
    pub(crate) heap: std::rc::Rc<typeudon_fold_core::heap::HeapTemplate>,
    heap_bytes: usize,
    /// Scratch of one run, all clear between runs.
    seen: std::cell::Cell<Vec<bool>>,
    program: std::rc::Rc<crate::machine::Program>,
    data: std::sync::Arc<crate::uasm::ParsedDataSection>,
    exports: std::rc::Rc<HashMap<String, u32>>,
    registry: Registry<Context<()>>,
    extern_names: ExternNames,
    blocked: HashMap<String, ExternBarrier>,
    affine: HashMap<u32, crate::affine_loop::Operation>,
}

fn load_error(error: Error) -> Barrier {
    if error.kind == ErrorKind::ResourceLimit {
        Barrier::ResourceLimit(error.message)
    } else {
        Barrier::Invalid(error.message)
    }
}

pub(crate) fn load_program<T: AsRef<str> + Into<typeudon_fold_core::heap::TypeDescriptor>>(
    bindings: &dyn Bindings,
    assembly: &crate::uasm::Listing,
    mut initial: impl FnMut(usize, &crate::uasm::DataDeclaration) -> Result<(Value, T), Error>,
    heap_bytes: usize,
) -> Result<LoadedProgram, Barrier> {
    let signatures: Vec<String> = assembly.signatures.clone();
    let mut registry = Registry::<Context<()>>::new();
    let mut blocked = HashMap::new();
    let mut conditional = HashMap::new();
    let mut computed = HashMap::new();
    let mut replayed = HashMap::new();
    for signature in &signatures {
        if let Some(count) = bindings.replayable_arguments(signature) {
            replayed.insert(signature.clone(), count);
            continue;
        }
        let reason = match bindings.bind(signature) {
            None => ExternBarrier::Unbound,
            Some(Binding {
                run_local: true,
                run: Run::Entry(entry),
                ..
            }) => {
                registry
                    .register(entry)
                    .map_err(|e| Barrier::Invalid(format!("{e:?}")))?;
                continue;
            }
            Some(binding) if binding.purity != Purity::Pure => ExternBarrier::Impure,
            Some(binding) if !binding.foldable && binding.exact_when == Exactness::Never => {
                ExternBarrier::NotFoldable
            }
            Some(Binding {
                run: Run::Compute { arguments, compute },
                foldable: true,
                ..
            }) => {
                computed.insert(signature.clone(), (compute, arguments + 1));
                continue;
            }
            Some(Binding {
                run: Run::Compute { .. },
                ..
            }) => ExternBarrier::NotFoldable,
            Some(Binding {
                foldable,
                exact_when,
                run: Run::Entry(entry),
                ..
            }) => {
                let count = entry.argument_count;
                registry
                    .register(entry)
                    .map_err(|e| Barrier::Invalid(format!("{e:?}")))?;
                if !foldable {
                    conditional.insert(signature.clone(), (exact_when, count));
                }
                continue;
            }
        };
        blocked.insert(signature.clone(), reason);
    }
    let crate::execution::LoadedExecution {
        heap,
        program,
        exports,
    } = crate::execution::load(assembly, &signatures, heap_bytes, |slot, declaration| {
        let (value, core_type) = initial(slot, declaration)?;
        let valid = match declaration.initializer {
            crate::uasm::DataInitializer::Null => {
                accepts(&declaration.declared_type, &value, core_type.as_ref())
            }
            crate::uasm::DataInitializer::This => {
                !is_scalar(&declaration.declared_type) && value == Value::Null
            }
        };
        if !valid {
            return Err(format!(
                "unsupported or mismatched initial value: {}",
                declaration.name
            )
            .into());
        }
        Ok((value, core_type))
    })
    .map_err(load_error)?;
    let first_extern = assembly.data.declarations.len() as u32;
    let extern_names = ExternNames {
        first: first_extern,
        entries: signatures
            .iter()
            .enumerate()
            .map(|(i, signature)| {
                let Value::String(original) = heap.get_value(first_extern + i as u32).unwrap()
                else {
                    unreachable!("extern slot is initialized as a string")
                };
                let action = if let Some(&count) = replayed.get(signature) {
                    ExternAction::Replay(count)
                } else if let Some(reason) = blocked.get(signature) {
                    ExternAction::Blocked(*reason)
                } else if let Some((compute, count)) = computed.remove(signature) {
                    ExternAction::Compute(compute, count)
                } else if let Some((rule, count)) = conditional.remove(signature) {
                    ExternAction::Conditional(rule, count)
                } else {
                    ExternAction::Registered
                };
                ExternMetadata {
                    original,
                    name: signature.clone(),
                    layout: bindings.operand_layout(signature),
                    action,
                    handler: Default::default(),
                }
            })
            .collect(),
    };
    let affine = signatures
        .iter()
        .enumerate()
        .filter(|(_, signature)| !blocked.contains_key(*signature))
        .filter_map(|(i, signature)| {
            let operation = bindings.affine_operation(signature)?;
            Some((first_extern + i as u32, operation))
        })
        .collect();
    Ok(LoadedProgram {
        heap: std::rc::Rc::new(
            typeudon_fold_core::heap::HeapTemplate::new(heap).map_err(load_error)?,
        ),
        heap_bytes,
        seen: Default::default(),
        program: std::rc::Rc::new(program),
        data: assembly.data.clone(),
        exports: std::rc::Rc::new(exports),
        registry,
        extern_names,
        blocked,
        affine,
    })
}

type SlotSet = rustc_hash::FxHashSet<u32>;

/// The inputs an entry overwrote.
type InputWrites = rustc_hash::FxHashSet<u32>;

#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_loaded(
    loaded: &LoadedProgram,
    entry: &str,
    limits: Limits,
    inputs: &[u32],
    frames: &crate::FrameProtocol,
    stop_at_barrier: bool,
    mut visits: Option<CutVisits<'_>>,
) -> Result<(Option<Stop>, Folded), Barrier> {
    if limits.heap_bytes != loaded.heap_bytes {
        return Err(Barrier::Invalid(
            "heap limit differs from loaded program".into(),
        ));
    }
    let LoadedProgram {
        program,
        data,
        exports,
        extern_names,
        blocked,
        affine,
        ..
    } = loaded;
    let entry_pc = *exports
        .get(entry)
        .ok_or_else(|| Barrier::Invalid("unknown entry".into()))?;
    // An unavoidable barrier can refuse an entry without copying even its heap roots.
    if !stop_at_barrier
        && let Some(barrier) =
            unavoidable_barrier(loaded.heap.initial(), program, entry_pc, blocked)
    {
        return Err(barrier);
    }
    let mut machine = Machine::new(
        loaded
            .heap
            .instantiate(loaded.heap_bytes)
            .map_err(load_error)?,
        entry_pc,
    );
    let mut gate = Gate {
        extern_names,
        adapter: ManagedAdapter::new(Some(()), loaded.registry.clone()),
        hit: None,
        hit_after_run: false,
        affine: affine.clone(),
        effects: Vec::new(),
    };
    let inputs = inputs.iter().copied().collect();
    let ignored = frames.cells().collect();
    if let Some(actual_steps) = limits.actual_steps {
        actual_steps.set(0);
    }
    if stop_at_barrier && !may_reach_fold_exit(program, entry_pc, &gate) {
        if let Some(spent) = limits.spent {
            spent.set(0);
        }
        if let Some(executed) = limits.executed {
            *executed.borrow_mut() = vec![false; program.instructions().count()];
        }
        return Err(Barrier::NoFoldableExit);
    }
    let mut reached = 0;
    let mut proved_at = None;
    let mut written_inputs = InputWrites::default();
    // The instructions reached, first arrivals in order, and a flag per address for them. Why the
    // flags are kept on the loaded program: clearing the reached ones costs what the run did, where
    // fresh ones cost the whole program at every entry.
    let mut seen = loaded.seen.take();
    if seen.is_empty() {
        let last = program.instructions().last().map_or(0, |op| op.address);
        seen = vec![false; last as usize + 1];
    }
    let mut executed = Vec::new();
    // In this mode there are no call frames.
    // Check the parsed instructions, rather than relying on text layout.
    let mut pending = HashMap::new();
    if let Some(request) = &visits {
        use crate::machine::Instruction;
        let eligible = frames.return_addresses.is_empty()
            && !program
                .instructions()
                .any(|op| matches!(op.instruction, Instruction::JumpIndirect(_)))
            && {
                for (ordinal, op) in program.instructions().enumerate() {
                    if request.ordinals.contains(&ordinal)
                        && matches!(op.instruction, Instruction::Push(_))
                    {
                        pending.insert(op.address, ordinal);
                    }
                }
                pending.len() == request.ordinals.len()
            };
        if !eligible {
            if request.finish_at_last {
                return Err(Barrier::Invalid("unsupported cut observation".into()));
            }
            pending.clear();
            visits = None;
        }
    }
    let mut pending_addresses = if visits.is_some() {
        let mut marks = vec![
            false;
            program
                .instructions()
                .last()
                .map_or(0, |op| op.address as usize + 1)
        ];
        for &address in pending.keys() {
            marks[address as usize] = true;
        }
        marks
    } else {
        Vec::new()
    };
    let observing = visits.is_some();
    let finish_at_last = visits.as_ref().is_some_and(|visits| visits.finish_at_last);
    let mut visit = |machine: &Machine,
                     steps,
                     written_inputs: &rustc_hash::FxHashSet<u32>,
                     effects: &[Effect]| {
        if !pending_addresses
            .get(machine.pc as usize)
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        pending_addresses[machine.pc as usize] = false;
        let ordinal = pending.remove(&machine.pc).expect("marked cut exists");
        let visits = visits.as_mut().expect("pending cuts have an observer");
        let accepted = (visits.observe)(
            ordinal,
            CutState {
                heap: &machine.heap,
                written_inputs,
                effects,
                steps,
                empty_stack: machine.stack.is_empty(),
            },
        );
        if !accepted {
            pending.clear();
            pending_addresses.fill(false);
        }
        finish_at_last && pending.is_empty()
    };
    let outcome = run(
        &mut machine,
        program,
        &mut gate,
        limits.fuel,
        inputs,
        data,
        &mut reached,
        &mut written_inputs,
        (&mut seen, &mut executed),
        observing.then_some(&mut visit as &mut VisitInstruction<'_>),
        finish_at_last,
        &ignored,
        &mut proved_at,
    );
    if let Some(spent) = limits.spent {
        spent.set(reached);
    }
    if let Some(actual_steps) = limits.actual_steps {
        actual_steps.set(proved_at.unwrap_or(reached));
    }
    if let Some(out) = limits.executed {
        *out.borrow_mut() = program
            .instructions()
            .map(|op| seen[op.address as usize])
            .collect();
    }
    for &address in &executed {
        seen[address as usize] = false;
    }
    loaded.seen.replace(seen);
    let stop = match &outcome {
        Err(Barrier::Extern { signature, .. }) if stop_at_barrier && !gate.hit_after_run => {
            stop_before_operands(&machine, program, signature)
        }
        _ => None,
    };
    let steps = match (outcome, &stop) {
        (Ok(steps), _) => steps,
        (Err(_), Some(stop)) => reached - stop.operands as u64,
        (Err(barrier), None) => return Err(barrier),
    };
    Ok((
        stop,
        Folded {
            heap: machine.heap,
            written_inputs,
            effects: gate.effects,
            steps,
        },
    ))
}

/// A conservative direct-control-flow proof: a path to a halt, indirect jump,
/// or potentially blocked extern means the evaluator must run as before. In
/// particular a call that never reaches its continuation can grow its frame
/// arrays forever without repeating the complete VM state. Merely having a
/// cycle is not enough to refuse folding; every path must lack a foldable exit.
fn may_reach_fold_exit(program: &crate::machine::Program, entry: u32, gate: &Gate<'_>) -> bool {
    use crate::machine::{END_ADDRESS, Instruction};
    let mut visited = std::collections::HashSet::new();
    let mut pending = vec![entry];
    while let Some(address) = pending.pop() {
        if address == END_ADDRESS {
            return true;
        }
        if !visited.insert(address) {
            continue;
        }
        let Some(op) = program.instruction_at(address) else {
            continue;
        };
        match op.instruction {
            Instruction::JumpIndirect(_) => return true,
            Instruction::Extern(operand) => {
                let Some(entry) = gate.extern_names.at(operand) else {
                    return true;
                };
                if matches!(
                    entry.action,
                    ExternAction::Blocked(_) | ExternAction::Conditional(..)
                ) {
                    return true;
                }
                pending.extend(op.next);
            }
            Instruction::Jump(target) => pending.push(target),
            Instruction::JumpIfFalse(target) => {
                pending.push(target);
                pending.extend(op.next);
            }
            _ => pending.extend(op.next),
        }
    }
    false
}

/// A barrier extern that every completion of the entry must pass, found
/// without running it. Whether the entry folds is decided exactly: it cannot,
/// because no run completes without a barrier. Which barrier is named is a
/// diagnostic only: when several arms end at different barriers, or an
/// earlier instruction would fault first, the original program meets some
/// other stop at run time, and the entry is kept either way. Control flow from `entry` is followed with branches
/// taken both ways, so a barrier on a path the data never takes does not
/// count: the entry is run and may still fold. An indirect jump may reach any
/// instruction or the end. `None` when some path ends without meeting a barrier.
fn unavoidable_barrier(
    heap: &Heap,
    program: &crate::machine::Program,
    entry: u32,
    blocked: &HashMap<String, ExternBarrier>,
) -> Option<Barrier> {
    use crate::machine::{END_ADDRESS, Instruction};
    use std::collections::HashSet;
    if blocked.is_empty() {
        return None;
    }
    let mut first = None;
    let mut seen = HashSet::new();
    let mut pending = vec![entry];
    while let Some(address) = pending.pop() {
        if address == END_ADDRESS {
            return None;
        }
        if !seen.insert(address) {
            continue;
        }
        let Some(op) = program.instruction_at(address) else {
            continue;
        };
        match op.instruction {
            Instruction::Extern(operand) => {
                if let Ok(Value::String(name)) = heap.get_value(operand)
                    && let Some(name) = name.to_rust_string()
                    && let Some(&reason) = blocked.get(&name)
                {
                    first.get_or_insert(Barrier::Extern {
                        signature: name,
                        reason,
                    });
                    continue;
                }
                pending.extend(op.next);
            }
            Instruction::Jump(target) => pending.push(target),
            Instruction::JumpIfFalse(target) => {
                pending.push(target);
                pending.extend(op.next);
            }
            Instruction::JumpIndirect(_) => return None,
            _ => pending.extend(op.next),
        }
    }
    first
}

#[allow(clippy::too_many_arguments)]
fn run(
    machine: &mut Machine,
    program: &crate::machine::Program,
    gate: &mut Gate<'_>,
    fuel: u64,
    mut inputs: SlotSet,
    data: &crate::uasm::ParsedDataSection,
    reached: &mut u64,
    written: &mut InputWrites,
    (seen, executed): (&mut [bool], &mut Vec<u32>),
    mut visit: Option<&mut VisitInstruction<'_>>,
    finish_at_last: bool,
    ignored: &rustc_hash::FxHashSet<u32>,
    proved_at: &mut Option<u64>,
) -> Result<u64, Barrier> {
    let mut repeat = crate::repeat::Repeat::new();
    let mut analyzed_loops = std::collections::HashSet::new();
    for step in 0..fuel {
        *reached = step;
        if repeat.repeats(
            step,
            machine.pc,
            &machine.stack,
            &machine.heap,
            inputs.len(),
        ) {
            return Err(Barrier::Diverges);
        }
        // The initial run already tracks reached instructions. Reuse this
        // bit to avoid invoking the optional observer on every loop iteration.
        let first_visit = seen.get_mut(machine.pc as usize).is_none_or(|mark| {
            let first = !std::mem::replace(mark, true);
            if first {
                executed.push(machine.pc);
            }
            first
        });
        if first_visit
            && let Some(visit) = &mut visit
            && visit(machine, step, written, &gate.effects)
        {
            return Ok(step);
        }
        match touches_input(machine, program, &inputs, gate.extern_names) {
            Some(Touch::Read(slot)) => {
                return Err(Barrier::Input(
                    data.declarations[slot as usize].name.clone(),
                ));
            }
            Some(Touch::Write(slot)) => {
                inputs.remove(&slot);
                written.insert(slot);
            }
            None => {}
        }
        let pc = machine.pc;
        match machine.step(program, gate) {
            Ok(Step::Halted) => {
                *reached = step + 1;
                return Ok(step + 1);
            }
            Ok(Step::Running) => {
                // A dedicated cut run must see requested first arrivals, even
                // if the uncut program cannot finish. Optional observations on
                // the initial run must not prevent the normal fuel proof.
                if machine.pc <= pc
                    && !finish_at_last
                    && !gate.affine.is_empty()
                    && machine.stack.is_empty()
                    && analyzed_loops.insert(machine.pc)
                    && crate::affine_loop::exhausts_fuel(
                        machine,
                        program,
                        fuel - step - 1,
                        |slot| {
                            slot < gate.extern_names.first
                                && !ignored.contains(&slot)
                                && !inputs.contains(&slot)
                        },
                        |slot| gate.affine_operation(&machine.heap, slot),
                    )
                {
                    // A failed cut still consumes its original logical budget,
                    // even when we prove exhaustion without executing it.
                    *proved_at = Some(step + 1);
                    *reached = fuel;
                    return Err(Barrier::Fuel);
                }
            }
            Err(error) => {
                return Err(gate.hit.take().unwrap_or_else(|| match error {
                    ManagedError::Heap(error)
                        if error.kind == typeudon_fold_core::ErrorKind::ResourceLimit =>
                    {
                        Barrier::ResourceLimit(error.to_string())
                    }
                    ManagedError::Extern(error) if error.kind == ErrorKind::ResourceLimit => {
                        Barrier::ResourceLimit(error.message)
                    }
                    ManagedError::Extern(error) => Barrier::Fault(error.message),
                    other => Barrier::Fault(format!("{other:?}")),
                }));
            }
        }
    }
    *reached = fuel;
    Err(Barrier::Fuel)
}

enum Touch {
    Read(u32),
    Write(u32),
}

/// What the instruction about to run does to a slot that is still an input.
/// A `PUSH` directly before `COPY` names the destination, and one directly
/// before an `EXTERN` that returns a value names its result operand; those
/// are writes. Every other `PUSH` of an input, and an indirect jump through
/// one, is a read.
fn touches_input(
    machine: &Machine,
    program: &crate::machine::Program,
    inputs: &SlotSet,
    extern_names: &ExternNames,
) -> Option<Touch> {
    use crate::machine::Instruction;
    if inputs.is_empty() {
        return None;
    }
    let op = program.instruction_at(machine.pc)?;
    let (slot, jump) = match op.instruction {
        Instruction::Push(slot) => (slot, false),
        Instruction::JumpIndirect(slot) => (slot, true),
        _ => return None,
    };
    inputs.get(&slot)?;
    if jump {
        return Some(Touch::Read(slot));
    }
    let next = op
        .next
        .and_then(|next| program.instruction_at(next))
        .map(|next| &next.instruction);
    let writes = match next {
        Some(Instruction::Copy) => true,
        Some(Instruction::Extern(operand)) => extern_names
            .resolve(&machine.heap, *operand)
            .is_some_and(|entry| entry.returns_value()),
        _ => false,
    };
    Some(if writes {
        Touch::Write(slot)
    } else {
        Touch::Read(slot)
    })
}

/// Whether a type is a scalar, an enum or String: a slot of one starts from a value.
fn is_scalar(declared: &str) -> bool {
    UdonType::named(declared).is_some_and(|row| row.class != Class::Struct)
}

/// Whether a scalar or String declaration can start from `value`.
fn accepts(declared: &str, value: &Value, core_type: &str) -> bool {
    let row = UdonType::named(declared);
    if let Some(row) = row
        && (row.class != Class::Struct || (row.holds)(value))
    {
        return (row.holds)(value) && core_type == row.core;
    }
    // A reference-typed slot starts null; a struct needs its own declaration.
    match value {
        // An array's slot is named after its element: `System.Int32` in `SystemInt32Array`.
        Value::Array(array) => {
            let element: String = array
                .element_type
                .chars()
                .filter(char::is_ascii_alphanumeric)
                .collect();
            declared == format!("{element}Array")
                && core_type == format!("{}[]", array.element_type)
        }
        other => matches!(other, Value::Null),
    }
}

/// Where the pushes before the extern the run stopped at begin, when the stack holds exactly
/// those pushes. Another stack means the original code cannot resume from the state, so the run
/// is reported as a plain barrier.
fn stop_before_operands(
    machine: &Machine,
    program: &crate::machine::Program,
    signature: &str,
) -> Option<Stop> {
    use crate::machine::Instruction;
    let instructions: Vec<_> = program.instructions().collect();
    let at = instructions
        .iter()
        .position(|op| op.address == machine.pc)?;
    let operands = instructions[..at]
        .iter()
        .rev()
        .take_while(|op| matches!(op.instruction, Instruction::Push(_)))
        .count();
    (machine.stack.len() == operands).then(|| {
        let resume_ordinal = at - operands;
        Stop {
            signature: signature.into(),
            resume: instructions[resume_ordinal].address,
            resume_ordinal,
            operands,
        }
    })
}
