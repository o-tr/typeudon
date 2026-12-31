//! Lowering for the unit tests of the crates below the backend, which cannot depend on it: they
//! analyse the IR that code generation receives, not the IR straight out of lowering, whose
//! shapes (`while` loops, `let`s nothing writes) the production pipeline never hands to an analysis.
pub use typeudon_backend::{EmitOptions, emit};
pub use typeudon_frontend::{CompileOptions, Lowered};

/// Lowers `source` and runs the HIR pass pipeline on it as the compiler does, except for the
/// passes that rewrite the program's functions (`Options::optimize`). Why not those: they inline
/// and specialise the small functions a test builds its program from, so the function under test
/// would no longer exist to be analysed.
pub fn compile_to_ir(source: &str, options: &CompileOptions<'_>) -> anyhow::Result<Lowered> {
    let mut lowered = typeudon_frontend::lower_source(source, options)?;
    typeudon_backend::pipeline::prepare(&mut lowered.ir, &lowered.helper_functions, &mut |_, _| {})
        .expect("the program is admitted");
    typeudon_backend::pipeline::optimise(
        &mut lowered.ir,
        &lowered.helper_functions,
        typeudon_backend::pipeline::Options {
            optimize: false,
            // Why not: slicing needs the driver's slice budget, which no test sets.
            slice_callees: false,
            slice_budget: None,
            budget: options.budget,
        },
        &mut |_, _| {},
    )?;
    Ok(lowered)
}
