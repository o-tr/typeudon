//! The census of the fields (`hir::census`): which module put each Number field in which cell.
//! A measurement only; nothing reads the rows back.

use super::*;
use crate::hir::diagnostics::Diagnostics;
use analysis::numeric_storage::Carrier;

/// One row per Number field of every shape, by the set that holds it.
pub(super) fn fields(program: &Program, facts: &ProgramFacts, diagnostics: &Diagnostics) {
    if !diagnostics.census.enabled() {
        return;
    }
    for (shape, fields) in &program.objects.shapes {
        for field in fields {
            let Ok((ty, _)) = field.writable_value() else {
                continue;
            };
            if ty.payload != Some(PayloadKind::Scalar(ScalarKind::Number)) || ty.null {
                continue;
            }
            let key = (*shape, field.identity());
            let (module, cell) = match facts.storage.field(key.0, key.1) {
                Carrier::Int32 => ("numeric_storage", "Int32"),
                Carrier::Int32Bits => ("numeric_storage", "Int32Bits"),
                _ => ("none", "Double"),
            };
            diagnostics.census.record(module, "field", cell, 1);
        }
    }
}

impl Emitter<'_> {
    /// Counts a locus the emitter put in `cell`. Why not in a validating emitter or
    /// while frames are settled: those run every body once more to settle facts and their output is discarded, so
    /// counting them would count the program several times and with a timing-dependent total.
    pub(super) fn census(&self, module: &'static str, locus: &'static str, cell: &'static str) {
        if !self.mode.validating && !self.settles_frames() {
            self.diagnostics.census.record(module, locus, cell, 1);
        }
    }
}
