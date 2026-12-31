//! Admission: the refusals that follow from the program and its facts alone, decided before any
//! body is emitted.
//!
//! Why only these: a refusal that reads the type or range of a value as the emitter holds it
//! (`value.ty` after flow refinement, a proved interval) mostly cannot be decided here yet.
//! The types the source checker assigned to operands are on the program
//! (`Program::operand_types`), and `admission_operands` decides the rules that read only
//! those. The emitter's refined types are now established before emission
//! (`ProgramFacts::expr_types`, see `expr_types`), but a rule moves here only after the
//! parity audit proves the pre-emission type equals the emitter's, and only
//! where the absence of a semantic type is a recorded residual rather than a new refusal on
//! a path the emitter never reaches; the rest stay in the emitter.
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::*;

/// Refusals of the compile request combined with the program, before facts are built. The result
/// is whether the program schedules async work across behaviours.
pub(super) fn request(program: &Program, options: &EmitOptions) -> Result<bool> {
    let shared_async = program
        .fields
        .iter()
        .any(|field| field.identity == hir::ASYNC_PEER_CONTEXT);
    typeudon_hir::ensure_supported!(
        !shared_async || options.slice_budget.is_none(),
        "cross-behaviour async scheduling under a slice budget is not supported yet"
    );
    if let Some(budget) = options.slice_budget {
        ensure!(budget > 0, "slice budget must be positive");
    }
    ensure!(
        options.slice_time_ms.is_none() || options.slice_budget.is_some(),
        "a slice time limit needs a slice budget: the instructions between two clock readings"
    );
    Ok(shared_async)
}

/// Refusals that read the call graph: a constructor cannot call itself.
pub(super) fn constructors(program: &Program, facts: &ProgramFacts<'_>) -> Result<()> {
    for function in program.functions.values() {
        typeudon_hir::ensure_supported!(
            !facts.call_graph.recursive(function.id) || function.kind != CallableKind::Constructor,
            "recursive constructors are unsupported"
        );
    }
    Ok(())
}

/// Refusals of async budget slicing.
pub(super) fn async_budget(
    program: &Program,
    facts: &mut ProgramFacts<'_>,
    answer: &async_budget_safety::Answer,
) -> Result<()> {
    ensure!(
        facts
            .suspending_functions
            .iter()
            .any(|id| facts.call_graph.entry_reachable(*id)),
        "async budget slicing requires reachable async work"
    );
    async_budget_input::validate(program, facts, answer)?;
    async_budget_safety::validate(program, facts, answer)
}

/// Refusals about the Promise handlers of a dropped `then`, found by walking the straight-line
/// statements of every function.
///
/// Why only straight-line statements of functions other than constructors: the emitter skips
/// statements it proves dead (the untaken arm of a constant comparison, whatever follows an abrupt
/// exit in a constructor), and a refusal there would be new. Branches and loops are therefore not
/// entered until the dead-statement decisions are made from facts this pass can read.
pub(super) fn promises(program: &Program, facts: &ProgramFacts<'_>) -> Result<()> {
    let mut identities: Vec<_> = program.functions.keys().copied().collect();
    identities.sort_unstable();
    for identity in identities {
        let function = &program.functions[&identity];
        if function.kind != CallableKind::Constructor {
            promise_block(program, facts, &function.body)?;
        }
    }
    Ok(())
}

fn promise_block(program: &Program, facts: &ProgramFacts<'_>, block: &Block) -> Result<()> {
    for statement in &block.statements {
        match &statement.kind {
            StmtKind::Block(inner) => promise_block(program, facts, inner)?,
            StmtKind::Eval(Expr {
                kind:
                    ExprKind::PromiseThen {
                        promise,
                        fulfilled,
                        rejected,
                    },
                ..
            }) => async_jobs::then::check_then(program, facts, promise, fulfilled, rejected)?,
            _ => {}
        }
        if !completion_flow::falls_through(std::slice::from_ref(statement)) {
            break;
        }
    }
    Ok(())
}

/// Refusals of module initializers that read behaviour instance state.
pub(super) fn modules(program: &Program, facts: &ProgramFacts<'_>) -> Result<()> {
    for declaration in &program.modules {
        facts
            .module_calls
            .check_behavior_access(&declaration.initializer)?;
    }
    // A peer queue may already contain another behaviour's work. It cannot
    // be drained as a private module checkpoint before peer entry.
    if program
        .fields
        .iter()
        .any(|field| field.identity == hir::ASYNC_PEER_CONTEXT)
        && facts
            .index
            .module_starts_jobs(|id| facts.exceptions.unreachable_expression(id))
    {
        typeudon_hir::bail_unsupported!(
            "module startup Promise reactions on a shared behaviour queue are not supported"
        );
    }
    Ok(())
}
