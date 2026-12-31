//! Ownership of a tsrs `Program`. `new_program` hands out a `&'static Program` and the nodes,
//! types and symbols read from it are lifetime-free handles, so nothing in the types stops a
//! handle from outliving the program. `OwnedProgram` therefore frees the program exactly once, on
//! every path including an error return or a panic, and callers keep the `Context` and every
//! handle derived from the program in locals declared after it so that they drop first.
#![allow(unsafe_code)]
use crate::fixed_files::{FixedFile, sharing_host};
use std::ops::Deref;
use std::sync::Arc;
use tsrs_compiler::{CompilerHost, Context, Program, ProgramOptions, new_program};
use tsrs_core::P;
use tsrs_tsoptions::ParsedCommandLine;

pub struct OwnedProgram(&'static Program, crate::files::Bases);

// Counts the programs this thread has created and not yet freed so a test can show that a failing
// check releases its program (feature `program-counter`).
#[cfg(feature = "program-counter")]
thread_local! {
    static LIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(feature = "program-counter")]
pub fn live_programs() -> usize {
    LIVE.with(std::cell::Cell::get)
}

impl OwnedProgram {
    /// The program of `config`, with files from `host`. The bundled libraries, and `fixed` if the
    /// program has a file of that name, are the process's shared ones.
    pub fn new(
        config: ParsedCommandLine,
        host: Arc<dyn CompilerHost>,
        fixed: Option<FixedFile>,
    ) -> Self {
        let mut options = ProgramOptions::new(P::new(config), sharing_host(host, fixed));
        options.stable_field_proof = Some(crate::check::field_stability::stable_field_for_pattern);
        options.written_pattern_alias_origin =
            Some(crate::check::regexp_constant::written_pattern_alias_origin);
        options.match_result_declaration_carrier =
            Some(crate::check::regexp_carrier::effective_declared_type);
        #[cfg(feature = "program-counter")]
        LIVE.with(|live| live.set(live.get() + 1));
        // tsrs leaves these off for a single CLI build, which exits right after, and then every
        // checker and loaded file stays in the thread's leak arena for the life of the process. A
        // batch or a test suite compiles many programs in one process, so each program's checkers,
        // diagnostics and loader data go to regions that `free_unshared_program` and the drop of
        // `regions` give back, limiting the memory retained across programs.
        options.checker_regions = true;
        options.checker_diagnostic_regions = true;
        options.regions = Some(Arc::new(tsrs_compiler::ProgramRegions::default()));
        // Why it cannot fail: only a cancelled context makes `new_program` return an error, and
        // the background context is never cancelled.
        Self(
            new_program(&Context::background(), options).expect("an uncancelled program load"),
            crate::files::Bases::default(),
        )
    }

    /// Where each of the named files starts in the program's offset space (see `crate::files`).
    pub(crate) fn set_bases<'n>(&mut self, files: impl IntoIterator<Item = (&'n str, u32)>) {
        let program = self.0;
        self.1 = crate::files::Bases::register(files.into_iter().map(|(name, base)| {
            let file = program
                .get_source_file(name)
                .expect("a file the program was built from");
            (file.as_node().get(), base)
        }));
    }

    /// Every configuration, syntactic, global and semantic diagnostic of the program.
    pub fn diagnostics(&self, ctx: &Context) -> Vec<P<tsrs_ast::Diagnostic>> {
        let mut diagnostics = self.0.get_config_file_parsing_diagnostics();
        diagnostics.extend(self.0.get_program_diagnostics());
        diagnostics.extend(self.0.get_syntactic_diagnostics(ctx, None));
        diagnostics.extend(self.0.get_global_diagnostics(ctx));
        diagnostics.extend(self.0.get_semantic_diagnostics(ctx, None));
        diagnostics
    }
}

impl OwnedProgram {
    /// A checker of its own over this program whose type parameters resolve to the types `bind`
    /// returns, minted by that checker. Why a fresh checker and not the pooled one: node and symbol
    /// links cache the first answer, so a body checked a second time under another environment would
    /// read the first environment's types and its narrowing; a checker with no links recomputes both. Only a written reference to the bound function's own
    /// type parameter is redirected; a class parameter reached through `this` is not. The caller declares
    /// the checker after this program so that it drops first. Used by the per-instance registration of generic bodies.
    pub fn instance_checker(
        &self,
        bind: impl FnOnce(
            &mut tsrs_checker::Checker,
        ) -> Vec<(P<tsrs_ast::Symbol>, P<tsrs_checker::Type>)>,
    ) -> Box<tsrs_checker::Checker> {
        let mut checker = tsrs_checker::new_checker(self.0);
        checker.stable_field_proof = self.0.stable_field_proof();
        checker.written_pattern_alias_origin = self.0.written_pattern_alias_origin();
        checker.match_result_declaration_carrier = self.0.match_result_declaration_carrier();
        checker.type_parameter_instance = bind(&mut checker);
        crate::check::synced_strings::declare(&mut checker, self);
        crate::check::declared_reads::declare(&mut checker, self);
        checker.absent_number_index = true;
        checker.absent_sent_value = true;
        // Building a copied type from a source node (an inferred record, for one) types that node
        // in this fresh checker before the bindings above are installed. Those links cached the
        // generic declaration's own bound parameter; nothing has been registered with this
        // checker yet, so forgetting them leaves it fresh for the instance's registration.
        if let Some(file) = self.0.get_source_file(&crate::check::input_path()) {
            checker.forget_binding_caches(file.as_node());
        }
        checker
    }
}

impl Deref for OwnedProgram {
    type Target = Program;
    fn deref(&self) -> &Program {
        self.0
    }
}

impl Drop for OwnedProgram {
    fn drop(&mut self) {
        #[cfg(feature = "program-counter")]
        LIVE.with(|live| live.set(live.get() - 1));
        // The remembered declarations point into the program, and a later one may reuse the addresses.
        crate::check::forget_library_declarations();
        // SAFETY: the program is freed once, here. Every value the compiler keeps from it is an
        // owned offset, enum, string, number or layout vector, and a handle borrowed from it never
        // outlives the `OwnedProgram` because callers declare handles and the `Context` after it.
        unsafe { tsrs_compiler::free_unshared_program(self.0) };
    }
}
