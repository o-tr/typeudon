//! Effect contracts used by instruction optimizations. A fold evaluator, a target's ability to
//! execute an extern, and its runtime effects are separate questions.
//! The implementations declare their effects alongside the operations. Target-only contracts
//! use the same registry, but do not register an evaluator. Unknown calls remain conservative.
mod effects;
pub mod fault_contracts;
pub mod host_effects;
mod id;
mod known;
mod native;
mod runtime_contracts;
pub use effects::{
    CatalogEntry, EXACT, Effect, Faults, Reads, SCALAR_TYPES, SignatureId, effect, entry, inputs,
    intern_owned_signature, intern_signature, interned_signature, inverse_comparison,
    signature_known, signature_text,
};
pub use id::{Class, Comparison, Element, ExternId, NamedType, Parameter, Scalar, Ty};
pub use known::KnownExtern;
pub use native::{
    KnownNativeGetter, NativeGetterShape, declared_native_member, signed_enum_domain,
};

/// The ABI signature of the extern whose parts are spelled by the arguments. A part outside the
/// catalog's types is a defect of the caller, which chose it from a type the compiler emits.
pub fn signature(class: &str, member: &str, parameters: &[&str], result: &str) -> String {
    ExternId::from_abi_parts(class, member, parameters, result)
        .unwrap_or_else(|| panic!("not a catalog extern: {class}.{member}"))
        .signature()
}
use rustc_hash::FxHashMap as HashMap;
use std::sync::OnceLock;
// Link the implementation crate so its inventory declarations are registered.
use typeudon_fold_dotnet_externs as _;
pub use typeudon_fold_vm::Purity;

fn table() -> &'static HashMap<&'static str, Purity> {
    static TABLE: OnceLock<HashMap<&'static str, Purity>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut effects = HashMap::default();
        for (signature, purity) in typeudon_fold_vm::declarations()
            .map(|d| (d.signature, d.purity))
            .chain(typeudon_fold_externs::rows().map(|row| (row.signature, row.purity)))
        {
            // A contradictory declaration may never make a call less effectful.
            effects
                .entry(signature)
                .and_modify(|previous| {
                    if *previous != purity {
                        *previous = Purity::Writes;
                    }
                })
                .or_insert(purity);
        }
        effects
    })
}

/// The declared effects, or None when the operation has no contract.
pub fn purity(signature: &str) -> Option<Purity> {
    entry(signature).map(|row| row.effect.memory)
}
