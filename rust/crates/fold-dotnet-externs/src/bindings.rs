//! The extern host the folder runs: each declared signature is bound to the handler its
//! declaration names.
use crate::arrays::{classify, register_array_extern};
use crate::handler;
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::Registry;
use typeudon_fold_vm::{Binding, Bindings, Exactness, Run, declarations};

/// The .NET primitive, `System.String` and `System.Math` externs that have a handler.
pub struct DotnetBindings;

impl Bindings for DotnetBindings {
    fn affine_operation(&self, signature: &str) -> Option<typeudon_fold_vm::AffineOperation> {
        declarations()
            .find(|d| d.signature == signature && d.purity == typeudon_fold_vm::Purity::Pure)?;
        handler(signature)?.affine()
    }

    fn bind(&self, signature: &str) -> Option<Binding> {
        if let Some((kind, element)) = classify(signature) {
            let mut registry = Registry::<Context<()>>::new();
            register_array_extern(&mut registry, signature, kind, element).ok()?;
            return Some(Binding {
                purity: kind.purity(),
                foldable: false,
                exact_when: Exactness::Never,
                run_local: true,
                run: Run::Entry(registry.entry(signature)?),
            });
        }
        let declaration = declarations().find(|d| d.signature == signature)?;
        let mut registry = Registry::<Context<()>>::new();
        handler(signature)?
            .register(&mut registry, signature)?
            .ok()?;
        Some(Binding {
            purity: declaration.purity,
            foldable: declaration.foldable,
            exact_when: declaration.options.exactness(),
            run_local: declaration.options.run_local(),
            run: Run::Entry(registry.entry(signature)?),
        })
    }
}
