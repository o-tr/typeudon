//! Explicitly configured execution of the assembler's supported UASM subset.
//! Heap slots and extern identifiers are local to this host, not Unity ABI claims.
use crate::machine::Program;
use std::collections::{HashMap, HashSet};
use typeudon_fold_core::{Error, Heap, Value};

pub(crate) struct LoadedExecution {
    pub heap: Heap,
    pub program: Program,
    pub exports: HashMap<String, u32>,
}

// Only the text-based test host supplies values out of declaration order.

pub(crate) fn load<T: Into<typeudon_fold_core::heap::TypeDescriptor>>(
    listing: &crate::uasm::Listing,
    signatures: &[String],
    heap_bytes: usize,
    mut initial: impl FnMut(usize, &crate::uasm::DataDeclaration) -> Result<(Value, T), Error>,
) -> Result<LoadedExecution, Error> {
    let declarations = &listing.data;
    let n = declarations.declarations.len();
    let len = n
        .checked_add(signatures.len())
        .and_then(|v| u32::try_from(v).ok())
        .ok_or("heap too large")?;
    let mut unique = HashSet::new();
    let mut externs = Vec::new();
    for (i, signature) in signatures.iter().enumerate() {
        if signature.is_empty() || !unique.insert(signature) {
            return Err("duplicate or empty signature".into());
        }
        externs.push((
            signature.clone(),
            u32::try_from(n + i).map_err(|_| "heap too large")?,
        ));
    }
    let parsed = listing.assemble(&externs).map_err(|e| e.to_string())?;
    let mut heap = Heap::with_limit(len, heap_bytes)?;
    for (slot, declaration) in parsed.data.declarations.iter().enumerate() {
        let (value, core_type) = initial(slot, declaration)?;
        heap.set(slot as u32, value, core_type)?;
    }
    for (signature, index) in externs {
        heap.set(index, Value::String(signature.into()), "System.String")?;
    }
    Ok(LoadedExecution {
        heap,
        program: parsed.program,
        exports: parsed.exports,
    })
}
