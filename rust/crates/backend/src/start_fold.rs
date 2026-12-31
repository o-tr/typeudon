//! Replaces `Start`, or the part of it that precedes the first call that must run at run time,
//! with its result when running it in the VM at compile time reaches the end of that part.
//!
//! Why `Start` only, and only as the sole export: the host delivers it once, so the heap it sees
//! is the header heap plus the serialized fields. Another entry may run before it (`OnEnable`,
//! https://docs.unity3d.com/Manual/ExecutionOrder.html, or `SendCustomEvent`) and nothing here
//! says what an entry reads or stores.
//! Why the replay is entered once: a later `SendCustomEvent` of `_start` runs on the state the
//! program has built up, so a flag sends every entry after the first to the old body. The replay
//! writes every slot the run changed, so the old body finds the state running it would have left.
//! Why the old body stays: return addresses sit in the heap as numbers, so deleting or inserting
//! code would move them; the new entry is appended and the old label renamed.
//! Why only a prefix: a call that must run at run time may change state the later code reads, so
//! nothing after the first such call can be evaluated from the header heap.
//! Why the cut is tried by running the program: the first arrival at an instruction is the same
//! state whatever branches led to it, so a replay that ends by jumping to that instruction is the
//! original run, provided the run reaches it; a flag set on the way proves that it does.

use crate::array_replay::{ReplayOp, array_replay_ops, array_replay_steps};
use crate::fold_bindings::FoldBindings;
use crate::instruction::{
    EntryLabel, ExportLabels, HeapSlot, Instruction, LabelId, SlotId, SlotKind,
};
use crate::listing::Layout;
use crate::{Artifact, HeapEntry};
use std::collections::HashMap;
use typeudon_fold_vm::{
    Barrier, Declared, Fold, FrameProtocol, Limits, Listing, PreparedProgram, Stop,
    evaluate_declared_at_cut,
};
use typeudon_hir::budget::{CompilationBudget, Resource};

/// Runs `_start` of an assembly from a header heap.
type Evaluate<'a> = dyn Fn(&Listing, &[Declared]) -> Result<Fold, Barrier> + 'a;
type EvaluateCuts<'a> = dyn Fn(&[usize]) -> Option<Vec<Option<Fold>>> + 'a;

/// The VM instructions a fold may spend; a program that outruns it is left to run on the device.
const FUEL: u64 = 24_000_000;
/// All the runs of one fold together: the run of the whole entry and the runs that look for a cut.
const POOL: u64 = FUEL;
const ENTRY: &str = "_start";
const OLD_ENTRY: &str = "__start_unfolded";
const RESUME: &str = "__start_resume";
const RAN: &str = "__start_ran";
const FALSE: &str = "__start_false";
const FIRST: &str = "__start_first";
/// How many places before the barrier extern are tried. Each try runs the program, and a try
/// that does not reach its place runs it to the barrier or to the fuel limit.
const MAX_CUTS: usize = 16;

/// The program as its instruction list and the parts of its text, which are the same program.
#[derive(Clone, Copy)]
pub(crate) struct Program<'a> {
    pub layout: &'a Layout,
    pub code: &'a [Instruction],
    pub heap: &'a [HeapSlot],
    pub names: &'a [EntryLabel<'a>],
}

/// What every step of a fold reads: the program, the two slots a cut run adds to the heap, and
/// where the VM's numbering of instructions points in the list.
struct Context<'a> {
    program: &'a Program<'a>,
    cut_slots: [HeapSlot; 2],
    /// The position in the list of each instruction, the labels left out: the VM numbers the
    /// instructions by this order.
    ordinals: Vec<usize>,
    /// A label no instruction names.
    fresh: usize,
}

impl<'a> Context<'a> {
    fn new(program: &'a Program<'a>) -> Self {
        let cut_slots = [CUT_TRUE, CUT_REACHED].map(|symbol| HeapSlot {
            kind: SlotKind::Internal,
            symbol: symbol.into(),
            ty: "SystemBoolean".into(),
            initializer: None,
        });
        let mut fresh = 0;
        let mut ordinals = Vec::new();
        for (at, instruction) in program.code.iter().enumerate() {
            match instruction {
                Instruction::Label(label)
                | Instruction::Jump(label)
                | Instruction::JumpIfFalse(label) => fresh = fresh.max(label.0 + 1),
                _ => {}
            }
            if !matches!(instruction, Instruction::Label(_)) {
                ordinals.push(at);
            }
        }
        Self {
            program,
            cut_slots,
            ordinals,
            fresh,
        }
    }

    fn ordinal(&self, at: usize) -> Option<usize> {
        self.ordinals.binary_search(&at).ok()
    }
}

/// Work to load or conservatively traverse one instruction listing and its slots.
pub(crate) fn fold_work(instructions: usize, slots: usize) -> u64 {
    (instructions as u64).saturating_add(slots as u64)
}

/// Account for setup and scans before running, and cap actual VM fuel by the remaining
/// compilation-wide allowance. The caller charges the spent fuel even on a barrier.
pub(crate) fn attempt_fuel(budget: &CompilationBudget, work: u64, pool: u64, cap: u64) -> u64 {
    if pool == 0 || !budget.try_charge(Resource::Work, work) {
        return 0;
    }
    pool.min(cap)
        .min(budget.remaining(Resource::Work).unwrap_or(u64::MAX))
}

/// Folds `_start`, or its prefix before the first barrier extern, when the replay is shorter than
/// the instructions it replaces. `inputs` are the serialized field slots, whose values the author
/// may change in the editor. `frames` is the compiler's call protocol: the call-frame cells, each group led by
/// its depth, and the return-address slots.
pub(crate) fn fold(
    artifact: &mut Artifact,
    program: &Program<'_>,
    inputs: &[u32],
    frames: &FrameProtocol,
    budget: &CompilationBudget,
) {
    fold_with_heap_limit(
        artifact,
        program,
        inputs,
        frames,
        typeudon_fold_core::limits::MAX_HEAP_BYTES,
        budget,
    );
}

fn fold_with_heap_limit(
    artifact: &mut Artifact,
    program: &Program<'_>,
    inputs: &[u32],
    frames: &FrameProtocol,
    heap_bytes: usize,
    budget: &CompilationBudget,
) -> Option<()> {
    let old_entry = program
        .names
        .iter()
        .find_map(|(label, name)| (*name == ENTRY).then_some(*label))?;
    // Why another export keeps `_start`: it may run first and store what `_start` reads, and
    // nothing here says what an entry reads or stores.
    if program.layout.code_exports.iter().any(|name| name != ENTRY) {
        return None;
    }
    // A string a header cannot spell leaves the program as it is.
    if artifact.heap.iter().any(|entry| entry.units.is_some()) {
        return None;
    }
    let work = fold_work(program.code.len(), program.heap.len());
    if !budget.try_charge(Resource::Work, work) {
        return None;
    }
    let original =
        program
            .layout
            .listing(&[program.heap], program.names, &[], &[], &[program.code])?;
    let ctx = Context::new(program);
    let heap: Vec<Declared> = artifact
        .heap
        .iter()
        .map(|entry| Declared {
            symbol: entry.symbol.clone(),
            ty: entry.ty.clone(),
            value: entry.value.clone(),
        })
        .collect();
    // The first run and every run that looks for a cut spend from one pool, so a program that
    // never finishes costs one budget and not one budget per cut.
    let pool = std::cell::Cell::new(POOL);
    let reached = std::cell::RefCell::new(Vec::new());
    let spent = std::cell::Cell::new(0);
    let ordinals = constructor_cut_ordinals(&ctx, frames);
    let Ok(prepared) =
        PreparedProgram::new(&FoldBindings, &original, &heap, heap_bytes, inputs, frames)
    else {
        return None;
    };
    // The prepared program holds what it needs of the listing.
    drop(original);
    let fuel = attempt_fuel(budget, work, POOL, FUEL);
    if fuel == 0 {
        return None;
    }
    let (stop, first, recorded) = prepared.evaluate_prefix_with_cuts(
        ENTRY,
        Limits {
            heap_bytes,
            fuel,
            spent: Some(&spent),
            actual_steps: None,
            executed: Some(&reached),
        },
        &ordinals,
    );
    pool.set(pool.get().saturating_sub(spent.get()));
    if !budget.try_charge(Resource::Work, spent.get()) {
        return None;
    }
    let reached = reached.into_inner();
    let recorded = std::cell::RefCell::new(recorded);
    let run = |assembly: &Listing, heap: &[Declared]| {
        let fuel = attempt_fuel(
            budget,
            fold_work(assembly.ops.len(), assembly.data.declarations.len()),
            pool.get(),
            FUEL,
        );
        if fuel == 0 {
            return Err(Barrier::Fuel);
        }
        let spent = std::cell::Cell::new(0);
        let outcome = evaluate_declared_at_cut(
            &FoldBindings,
            assembly,
            heap,
            ENTRY,
            Limits {
                heap_bytes,
                fuel,
                spent: Some(&spent),
                actual_steps: None,
                executed: None,
            },
            inputs,
            frames,
        );
        pool.set(pool.get().saturating_sub(spent.get()));
        if !budget.try_charge(Resource::Work, spent.get()) {
            return Err(Barrier::Fuel);
        }
        outcome
    };
    let batch = |ordinals: &[usize]| {
        let mut recorded = recorded.borrow_mut();
        if ordinals
            .iter()
            .all(|ordinal| recorded.contains_key(ordinal))
        {
            let cuts = ordinals
                .iter()
                .map(|ordinal| recorded.remove(ordinal).unwrap())
                .collect();
            return Some(charge_cuts(&pool, cuts));
        }
        if ordinals.len() < 2 {
            return None;
        }
        let fuel = attempt_fuel(budget, work, pool.get(), FUEL);
        if fuel == 0 {
            return None;
        }
        let spent = std::cell::Cell::new(0);
        let cuts = prepared.evaluate_cuts(
            ENTRY,
            Limits {
                heap_bytes,
                spent: Some(&spent),
                ..Limits::new(fuel)
            },
            ordinals,
        );
        if !budget.try_charge(Resource::Work, spent.get()) {
            return None;
        }
        Some(charge_cuts(&pool, cuts?))
    };
    let (fold, resume) = match (stop, first) {
        (_, Err(Barrier::ResourceLimit(_))) => return None,
        (None, Ok(fold)) => (fold, None),
        // The run stopped in front of the extern's operands: that state is the prefix's, so
        // cutting the program there and running it again would repeat the work.
        (Some(stop), Ok(fold)) => match resume_point(&ctx, &stop) {
            Some(at) => (fold, Some(at)),
            None => match cut_prefix(&ctx, &heap, &stop.signature, &reached, &run, Some(&batch)) {
                Some((fold, cut)) => (fold, Some(cut)),
                None => return None,
            },
        },
        (None, Err(Barrier::Extern { signature, .. })) => {
            match cut_prefix(&ctx, &heap, &signature, &reached, &run, Some(&batch)) {
                Some((fold, cut)) => (fold, Some(cut)),
                None => return None,
            }
        }
        // The prefix leaves an array in a slot the program observes, which a header cannot
        // spell, so the cut moves to where an array is made.
        (Some(_), Err(_)) => match array_cut(&ctx, &heap, &reached, &run, Some(&batch)) {
            Some((fold, cut)) => (fold, Some(cut)),
            None => return None,
        },
        (None, Err(_)) => return None,
    };
    write_replay(artifact, program, &ctx, old_entry, &fold, resume)
}

/// The instructions the replay of `fold` runs, against the `steps` it stands for.
fn replay_cost(fold: &Fold) -> u64 {
    // The first entry runs a push, a jump if false, a push, a push and a copy; each write is a
    // push, a push and a copy, then the jump on.
    fold.writes.len() as u64 * 3
        + fold.cultures.len() as u64 * 2
        + array_replay_steps(fold)
        + fold
            .effects
            .iter()
            .map(|call| call.operands.len() as u64 + 1)
            .sum::<u64>()
        + 6
}

/// Appends the replay of what the cut run did and assembles the program that enters it first.
fn write_replay(
    artifact: &mut Artifact,
    program: &Program<'_>,
    ctx: &Context<'_>,
    old_entry: LabelId,
    fold: &Fold,
    resume: Option<usize>,
) -> Option<()> {
    if replay_cost(fold) >= fold.steps {
        return None;
    }
    // The heap without the slots of a cut run, then the slots of the replay in the order it uses them.
    let mut slots = program.heap.to_vec();
    let declare = |slots: &mut Vec<HeapSlot>, symbol: &str, ty: &str| {
        slots.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: symbol.into(),
            ty: ty.into(),
            initializer: None,
        });
    };
    declare(&mut slots, RAN, "SystemBoolean");
    declare(&mut slots, FALSE, "SystemBoolean");
    artifact.heap.push(HeapEntry {
        symbol: RAN.into(),
        ty: "SystemBoolean".into(),
        value: "true".into(),
        units: None,
    });
    artifact.heap.push(HeapEntry {
        symbol: FALSE.into(),
        ty: "SystemBoolean".into(),
        value: "false".into(),
        units: None,
    });
    let mut ops = Vec::new();
    for (index, write) in fold.writes.iter().enumerate() {
        let constant = format!("__fold_{index}");
        declare(&mut slots, &constant, &write.ty);
        ops.push(ReplayOp::Push(constant.clone()));
        ops.push(ReplayOp::Push(write.symbol.clone()));
        ops.push(ReplayOp::Copy);
        artifact.heap.push(HeapEntry::replayed(
            constant,
            write.ty.clone(),
            write.value.clone(),
        ));
    }
    // Why a call and not a constant: no header spells the culture, and the call is the one the
    // program made, with the slot itself as its result.
    for symbol in &fold.cultures {
        ops.push(ReplayOp::Push(symbol.clone()));
        ops.push(ReplayOp::Extern(
            typeudon_fold_vm::INVARIANT_CULTURE_EXTERN.into(),
            1,
        ));
    }
    ops.extend(array_replay_ops(
        artifact,
        &mut |symbol, ty| declare(&mut slots, symbol, ty),
        "__fold_array",
        fold,
    ));
    // Why the operands are fresh constants and not the slots the run read them from: a slot
    // holds its final value by the time the calls are replayed, and may be one the program reads.
    for (index, call) in fold.effects.iter().enumerate() {
        for (position, operand) in call.operands.iter().enumerate() {
            let constant = format!("__fold_effect_{index}_{position}");
            declare(&mut slots, &constant, &operand.ty);
            ops.push(ReplayOp::Push(constant.clone()));
            artifact.heap.push(HeapEntry::replayed(
                constant,
                operand.ty.clone(),
                operand.value.clone(),
            ));
        }
        ops.push(ReplayOp::Extern(
            call.signature.clone(),
            call.operands.len(),
        ));
    }
    let by_name: HashMap<&str, SlotId> = slots
        .iter()
        .enumerate()
        .map(|(index, slot)| (slot.symbol.as_str(), SlotId(index)))
        .collect();
    let slot = |name: &str| by_name[name];
    let code = program.code;
    let (entry, first_label, resume_label) = (
        LabelId(ctx.fresh),
        LabelId(ctx.fresh + 1),
        LabelId(ctx.fresh + 2),
    );
    // The label of the resume instruction is reused if it has one. The instruction pass has
    // coalesced labels, and inserting another here would create two symbols at the same address.
    // Inserting an instruction instead would invalidate the already resolved return addresses.
    let (target, inserted) = match resume {
        Some(at) => match at.checked_sub(1).map(|before| &code[before]) {
            Some(Instruction::Label(existing)) => (Jump::To(*existing), None),
            _ => (Jump::To(resume_label), Some(at)),
        },
        None => (Jump::End, None),
    };
    let mut tail = vec![
        Instruction::Label(entry),
        Instruction::Push(slot(RAN)),
        Instruction::JumpIfFalse(old_entry),
        Instruction::Label(first_label),
        Instruction::Push(slot(FALSE)),
        Instruction::Push(slot(RAN)),
        Instruction::Copy,
    ];
    tail.extend(ops.iter().map(|op| match op {
        ReplayOp::Push(name) => Instruction::Push(slot(name)),
        ReplayOp::Copy => Instruction::Copy,
        ReplayOp::Extern(signature, operands) => {
            Instruction::Extern(signature.as_str().into(), *operands)
        }
    }));
    tail.push(match target {
        Jump::To(label) => Instruction::Jump(label),
        Jump::End => Instruction::Return,
    });
    let mut names: Vec<EntryLabel<'_>> = program
        .names
        .iter()
        .map(|&(label, name)| (label, if label == old_entry { OLD_ENTRY } else { name }))
        .collect();
    names.push((entry, ENTRY));
    names.push((first_label, FIRST));
    let label = [Instruction::Label(resume_label)];
    let parts: Vec<&[Instruction]> = match inserted {
        Some(at) => {
            names.push((resume_label, RESUME));
            vec![&code[..at], &label, &code[at..], &tail]
        }
        None => vec![code, &tail],
    };
    artifact.assembly =
        program
            .layout
            .assemble(&slots, &ExportLabels::new(&names), &[], &[], &parts);
    Some(())
}

enum Jump {
    To(LabelId),
    End,
}

/// The old variants spend independently in textual order, including five
/// synthetic instructions and failed header replays. Preserve that budget,
/// even though we ran the common prefix only once.
fn charge_cuts(pool: &std::cell::Cell<u64>, cuts: Vec<typeudon_fold_vm::Cut>) -> Vec<Option<Fold>> {
    cuts.into_iter()
        .map(|cut| {
            let available = pool.get().min(FUEL);
            let cost = cut.steps.saturating_add(5);
            pool.set(pool.get() - available.min(cost));
            if cost > available {
                None
            } else {
                cut.fold.ok()
            }
        })
        .collect()
}

/// [`fold_prefix`] at `barrier`, and where an array is made when that leaves an array behind
/// that the program observes.
fn cut_prefix(
    ctx: &Context<'_>,
    heap: &[Declared],
    barrier: &str,
    reached: &[bool],
    run: &Evaluate<'_>,
    batch: Option<&EvaluateCuts<'_>>,
) -> Option<(Fold, usize)> {
    fold_prefix(ctx, heap, barrier, reached, run, batch)
        .or_else(|| array_cut(ctx, heap, reached, run, batch))
}

/// Of the [`fold_prefix`] of each call that makes an array, the one that saves the most.
fn array_cut(
    ctx: &Context<'_>,
    heap: &[Declared],
    reached: &[bool],
    run: &Evaluate<'_>,
    batch: Option<&EvaluateCuts<'_>>,
) -> Option<(Fold, usize)> {
    array_makers(ctx.program.code)
        .iter()
        .filter_map(|maker| fold_prefix(ctx, heap, maker, reached, run, batch))
        // Why not the first: a constructor the run reaches early would hide a later call.
        // Why not the longest: its arrays can cost more to replay than it ran.
        .max_by_key(|(fold, _)| fold.steps.saturating_sub(replay_cost(fold)))
}

/// The position of the instruction a stop resumes at, when that instruction and the extern it
/// precedes are what the stop says. The VM numbers instructions by address and the list holds
/// them in the same order; a mismatch leaves the cut to be found by the extern.
fn resume_point(ctx: &Context<'_>, stop: &Stop) -> Option<usize> {
    let code = ctx.program.code;
    let resume = *ctx.ordinals.get(stop.resume_ordinal)?;
    let call = *ctx.ordinals.get(stop.resume_ordinal + stop.operands)?;
    (matches!(code[resume], Instruction::Push(_))
        && matches!(&code[call], Instruction::Extern(signature, _) if signature.as_str() == stop.signature))
    .then_some(resume)
}

/// The longest prefix of `_start` that runs to a call of `barrier`: the fold of the run up to the
/// start of that call's operands, and the position in the code where the original resumes. The
/// instruction there is two words long, because the evaluated program replaces it with a jump of
/// the same size and no later address moves.
fn fold_prefix(
    ctx: &Context<'_>,
    heap: &[Declared],
    barrier: &str,
    reached: &[bool],
    run: &Evaluate<'_>,
    batch: Option<&EvaluateCuts<'_>>,
) -> Option<(Fold, usize)> {
    let mut best: Option<(Fold, usize, u64)> = None;
    let cuts: Vec<usize> = cut_points(ctx.program.code, barrier)
        .into_iter()
        .take(MAX_CUTS)
        // The original run proves which candidates it reached.
        .filter(|cut| {
            reached.len() != ctx.ordinals.len()
                || !ctx.ordinal(*cut).is_some_and(|ordinal| !reached[ordinal])
        })
        .collect();
    // Reuse recorded first arrivals even for a single cut. The batch callback
    // preserves the individual fallback when no recorded state is available.
    if !cuts.is_empty()
        && reached.len() == ctx.ordinals.len()
        && let Some(batch) = batch
        && let Some(ordinals) = cuts
            .iter()
            .map(|cut| ctx.ordinal(*cut))
            .collect::<Option<Vec<_>>>()
        && let Some(folds) = batch(&ordinals)
    {
        for (cut, fold) in cuts.iter().zip(folds) {
            if let Some(fold) = fold
                && best
                    .as_ref()
                    .is_none_or(|(_, _, longest)| fold.steps > *longest)
            {
                let steps = fold.steps;
                best = Some((fold, *cut, steps));
            }
        }
        return best.map(|(fold, cut, _)| (fold, cut));
    }
    for cut in cuts {
        let Some((fold, steps)) = run_to(ctx, heap, cut, run) else {
            continue;
        };
        if best.as_ref().is_none_or(|(_, _, longest)| steps > *longest) {
            best = Some((fold, cut, steps));
        }
    }
    best.map(|(fold, cut, _)| (fold, cut))
}

/// The constructors of arrays the code calls, in order of first call.
fn array_constructors(code: &[Instruction]) -> Vec<String> {
    externs_where(code, |signature| {
        typeudon_externs::entry(signature).is_some_and(|row| row.id.is_array_constructor())
    })
}

/// Every extern of the code that returns an array: the constructors and, after them, the calls that
/// make one another way (`ToCharArray`, `Split`), whose result a cut cannot hold live either.
fn array_makers(code: &[Instruction]) -> Vec<String> {
    let mut found = array_constructors(code);
    for signature in externs_where(code, |signature| {
        typeudon_externs::entry(signature).is_some_and(|row| {
            matches!(row.id.value_result(), Some(typeudon_externs::Ty::Array(_)))
        })
    }) {
        if !found.contains(&signature) {
            found.push(signature);
        }
    }
    found
}

fn externs_where(code: &[Instruction], wanted: impl Fn(&str) -> bool) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for instruction in code {
        let Instruction::Extern(signature, _) = instruction else {
            continue;
        };
        if wanted(signature.as_str()) && !found.iter().any(|f| f == signature.as_str()) {
            found.push(signature.as_str().to_string());
        }
    }
    found
}

/// Speculatively record constructor cuts during the initial run. Only the
/// first sixteen across groups are recorded; all other candidates retain the
/// existing per-group or individual fallback and original fuel budget.
fn constructor_cut_ordinals(ctx: &Context<'_>, frames: &FrameProtocol) -> Vec<usize> {
    let code = ctx.program.code;
    let constructors = array_constructors(code);
    if !frames.return_addresses.is_empty() || constructors.is_empty() {
        return Vec::new();
    }
    constructors
        .iter()
        .flat_map(|signature| cut_points(code, signature).into_iter().take(MAX_CUTS))
        .filter_map(|cut| ctx.ordinal(cut))
        .take(MAX_CUTS)
        .collect()
}

/// The positions where the operands of a call of `barrier` begin: the run of pushes before its
/// extern, or the extern itself when it has none.
fn cut_points(code: &[Instruction], barrier: &str) -> Vec<usize> {
    let mut group_start = None;
    let mut cuts = Vec::new();
    for (at, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::Push(_) => {
                group_start.get_or_insert(at);
            }
            Instruction::Extern(signature, _) if signature.as_str() == barrier => {
                cuts.push(group_start.take().unwrap_or(at));
            }
            _ => group_start = None,
        }
    }
    cuts
}

const CUT_REACHED: &str = "__start_cut_reached";
const CUT_TRUE: &str = "__start_cut_true";

/// Runs `_start` until it first reaches the instruction at `cut`, and returns the state it leaves
/// there and the instructions it spent. `None` when the run does not get there.
fn run_to(ctx: &Context<'_>, heap: &[Declared], cut: usize, run: &Evaluate) -> Option<(Fold, u64)> {
    const STOP: &str = "__start_cut_stop";
    const SUFFIX: &str = "__start_cut_suffix";
    const AFTER: &str = "__start_cut_after";
    let code = ctx.program.code;
    let true_slot = SlotId(ctx.program.heap.len());
    let reached_slot = SlotId(ctx.program.heap.len() + 1);
    let (stop, suffix, after) = (
        LabelId(ctx.fresh),
        LabelId(ctx.fresh + 1),
        LabelId(ctx.fresh + 2),
    );
    // The cut instruction becomes a jump to a block that records the arrival and ends the run. The
    // block `SUFFIX` holds the replaced instruction, so that the code after the cut still counts as
    // code the program can run, which decides which of the slots the prefix wrote must be replayed.
    let jump = [Instruction::Jump(stop), Instruction::Label(after)];
    let block = [
        Instruction::Label(stop),
        Instruction::Push(true_slot),
        Instruction::Push(reached_slot),
        Instruction::Copy,
        Instruction::Return,
        Instruction::Label(suffix),
        code[cut].clone(),
        Instruction::Jump(after),
    ];
    let mut names = ctx.program.names.to_vec();
    names.extend([(stop, STOP), (suffix, SUFFIX), (after, AFTER)]);
    let variant = ctx.program.layout.listing(
        &[ctx.program.heap, &ctx.cut_slots],
        &names,
        &[CUT_REACHED],
        &[SUFFIX],
        &[&code[..cut], &jump, &code[cut + 1..], &block],
    )?;
    let mut declared = heap.to_vec();
    declared.push(Declared {
        symbol: CUT_TRUE.into(),
        ty: "SystemBoolean".into(),
        value: "true".into(),
    });
    let mut fold = run(&variant, &declared).ok()?;
    let reached = fold
        .writes
        .iter()
        .position(|write| write.symbol == CUT_REACHED)?;
    fold.writes.remove(reached);
    // The jump to the block and the block's four instructions are not the prefix's.
    let steps = fold.steps.checked_sub(5)?;
    fold.steps = steps;
    Some((fold, steps))
}
