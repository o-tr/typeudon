//! The HIR pass pipeline between lowering and code generation, as one library function so that
//! the compiler and tests run the same passes in the same order.
use crate::Result;
use typeudon_hir::{FunctionId, HashSet, Program, budget::CompilationBudget};

/// What selects the optimisation passes.
#[derive(Clone, Copy)]
pub struct Options<'a> {
    pub optimize: bool,
    pub slice_callees: bool,
    /// The slice budget the program is emitted with, which decides how arrays are held.
    pub slice_budget: Option<u32>,
    /// What the solves a pass runs are charged to and cancelled by.
    pub budget: &'a CompilationBudget,
}

/// The passes that run before the program's ABI call sites are collected. `observe` is told the
/// name of each pass after it ran.
pub fn prepare(
    ir: &mut Program,
    helpers: &HashSet<FunctionId>,
    observe: &mut dyn FnMut(&str, &Program),
) -> Result<()> {
    typeudon_hir_passes::unwritten_lets::demote(ir);
    typeudon_hir_passes::expand_bigint_compounds::expand(ir)?;
    typeudon_analysis::stale_narrowings::widen(ir)?;
    observe("stale_narrowings", ir);
    typeudon_analysis::handover::choose(ir);
    crate::unlink_unreached_helpers(ir, helpers);
    observe("unlink_unreached_helpers", ir);
    Ok(())
}

/// The passes that admission and code generation expect to have run.
pub fn optimise(
    ir: &mut Program,
    helpers: &HashSet<FunctionId>,
    options: Options<'_>,
    observe: &mut dyn FnMut(&str, &Program),
) -> Result<()> {
    if options.optimize {
        typeudon_hir_passes::constant_copies::join_initializers(ir);
        observe("join_initializers", ir);
        // Why before the others: inlining and unrolling erase the calls it copies for. Why only
        // here: what it copies has a budget, so no verdict may rest on it, and the program
        // as written, which every verdict comes from, keeps one parameter for all callers.
        let emitted = crate::EmitOptions {
            optimize: true,
            slice_budget: options.slice_budget,
            budget: options.budget,
            ..Default::default()
        };
        typeudon_hir_passes::specialise_arrays::specialise(
            ir,
            helpers,
            &|before, trial, copies| crate::copy_gains::functions(before, trial, copies, &emitted),
        )?;
        observe("specialise_arrays", ir);
        typeudon_hir_passes::inline_accessors::inline(ir);
        observe("inline_accessors", ir);
        typeudon_hir_passes::inline_guards::inline_guards(ir, helpers)?;
        observe("inline_guards", ir);
        typeudon_hir_passes::inline_methods::inline_methods(ir, helpers)?;
        observe("inline_methods", ir);
        typeudon_hir_passes::scalar_instances::replace(ir, helpers)?;
        observe("scalar_instances", ir);
        typeudon_hir_passes::specialise_calls::specialise(ir, helpers)?;
        observe("specialise_calls", ir);
        if unroll_loops(ir)? {
            observe("unroll_loops", ir);
            // Why again: a call in a copy is passed constants, which only now a callee is copied
            // for.
            typeudon_hir_passes::specialise_calls::specialise(ir, helpers)?;
            observe("specialise_calls", ir);
        }
        typeudon_hir_passes::rotate_loops::rotate(ir)?;
        promote_receiver_fields(ir, options.budget)?;
        observe("promote_fields", ir);
        crate::split_open_entries(ir, options.budget)?;
        observe("split_open_entries", ir);
    }
    if options.slice_callees {
        if !ir.objects.views.is_empty() && ir.functions.values().any(|f| f.is_async) {
            let receiver_facts = typeudon_analysis::refine::analyze(ir);
            typeudon_hir_passes::devirtualize_views::specialize(ir, |id| {
                receiver_facts.view_receiver(id)
            })?;
            observe("devirtualize_views", ir);
        }
        typeudon_hir_passes::slice_callees::specialize(ir, helpers)?;
        observe("slice_callees", ir);
    }
    if options.optimize {
        split_instances(ir, options.budget)?;
        observe("split_instances", ir);
    }
    Ok(())
}

/// Writes out or divides the loops whose trips are known.
fn unroll_loops(ir: &mut Program) -> Result<bool> {
    use typeudon_hir_passes::unroll_loops::{tables, unroll};
    let mut tables = tables(ir);
    if !tables.is_empty() {
        let unchanged = typeudon_analysis::escape::Escape::unchanged_module_array_trees(ir);
        tables.retain(|id, _| unchanged.contains(id));
    }
    let locals = typeudon_analysis::loop_summary::immutable_integer_locals(ir);
    let bindings = typeudon_hir_passes::unroll_loops::declared(ir);
    let events = typeudon_hir::flow::Index::build(ir).events().clone();
    unroll(ir, &tables, &events, &|preceding, looped| {
        typeudon_analysis::loop_summary::trips(preceding, looped, &locals, &tables, &bindings)
    })
}

/// Keeps the fields a loop writes in locals for the classes whose instance lives in fixed cells.
/// Why the fixed classes are found only when a loop could use them: the proof reads the whole
/// program.
fn promote_receiver_fields(ir: &mut Program, budget: &CompilationBudget) -> Result<()> {
    let wanted = typeudon_hir_passes::promote_fields::shapes(ir);
    if wanted.is_empty() {
        return Ok(());
    }
    let fixed = {
        let index = typeudon_hir::flow::Index::build(ir);
        let await_facts = crate::async_await::analyze(ir, &index)?;
        typeudon_analysis::receiver_objects::analyze(
            ir,
            &index.project_call_graph(),
            &index,
            &await_facts.suspend,
            typeudon_hir::diagnostics::Diagnostics::disabled(),
        )
    };
    let counted = typeudon_analysis::integer_ranges::append_cursors(ir);
    let effects = {
        let index = typeudon_hir::flow::Index::build(ir);
        typeudon_analysis::effects::Analysis::new_with_budget(ir, &index, budget)
    };
    // Why before any range is solved: an operation counted as raising although it cannot only keeps
    // its loop as written.
    let exceptions = typeudon_analysis::exception_flow::analyze_unproven(ir);
    let callers = typeudon_hir_passes::promote_fields::Callers {
        touches: &|function, field| effects.may_touch(function, field),
        may_alias: &typeudon_analysis::effects::may_alias_places,
        raises: &|expr| exceptions.expression(expr),
    };
    typeudon_hir_passes::promote_fields::promote(ir, &fixed, &counted, &callers)
}

/// Gives a class of its own to each instance of a class that can be alive beside another instance,
/// so that every one of them can keep its fields in fixed cells, and to fixed instances whose
/// constructions pass different constants, where the copy gives a field a cheaper cell.
fn split_instances(ir: &mut Program, budget: &CompilationBudget) -> Result<()> {
    use typeudon_hir_passes::split_instances::{Class, Site, constant_groups, split};
    let found = {
        let index = typeudon_hir::flow::Index::build(ir);
        let await_facts = crate::async_await::analyze(ir, &index)?;
        typeudon_analysis::receiver_objects::analyze_sites(
            ir,
            &index.project_call_graph(),
            &index,
            &await_facts.suspend,
            typeudon_hir::diagnostics::Diagnostics::disabled(),
        )
    };
    let built = |class: typeudon_analysis::receiver_objects::ClassSites| {
        let sites: Vec<Site> = class
            .sites
            .into_iter()
            .map(|site| Site {
                binding: site.binding,
                function: site.function,
                factory: site.factory,
                constants: site.constants,
            })
            .collect();
        (class.shape, sites)
    };
    let overlapping: Vec<Class> = found
        .overlapping
        .into_iter()
        .map(|class| {
            let (shape, sites) = built(class);
            Class {
                shape,
                variants: (0..sites.len()).collect(),
                sites,
            }
        })
        .collect();
    split(ir, &overlapping)?;
    let apart = constant_groups(ir, found.apart.into_iter().map(built).collect());
    crate::copy_gains::split(ir, apart, budget)
}
