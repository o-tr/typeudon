//! Direct lifts are emitted before their captured callable classes exist.
//! The selected lift registers the actual generated parameter allocation; the
//! common closed-storage proof supplies its class type once classes exist.
use super::*;
use crate::check::{ClosureCapture, MethodSignature};
use oxc_allocator::{Address, UnstableAddress};

struct Entry {
    ordinal: usize,
    address: Address,
    capture: ClosureCapture,
}

#[derive(Default)]
pub(in crate::tsnormalize) struct DirectEntries {
    functions: HashMap<SourceOffset, Option<std::vec::Vec<Entry>>>,
}

impl DirectEntries {
    pub(in crate::tsnormalize) fn record<'a>(
        &mut self,
        function: &Function<'_>,
        owner: SourceOffset,
        captures: impl Iterator<Item = &'a ClosureCapture>,
        signature: &MethodSignature,
    ) {
        if function.id.as_ref().map(|id| id.span.start) != Some(owner.0) {
            return;
        }
        let entries: std::vec::Vec<_> = function
            .params
            .items
            .iter()
            .zip(captures)
            .zip(&signature.parameters)
            .enumerate()
            .filter_map(|(ordinal, ((parameter, capture), checked))| {
                if capture.generated_callable_capture().is_none()
                    || checked.ty != capture.ty
                    || parameter.type_annotation.is_some()
                    || parameter.optional
                    || parameter.initializer.is_some()
                {
                    return None;
                }
                let BindingPattern::BindingIdentifier(binding) = &parameter.pattern else {
                    return None;
                };
                Some(Entry {
                    ordinal,
                    address: binding.unstable_address(),
                    capture: capture.clone(),
                })
            })
            .collect();
        if !entries.is_empty() {
            self.functions
                .entry(owner)
                .and_modify(|old| *old = None)
                .or_insert(Some(entries));
        }
    }

    pub(in crate::tsnormalize) fn apply<'a>(
        self,
        allocator: &'a Allocator,
        program: &mut Program<'a>,
        signatures: &HashMap<SourceOffset, MethodSignature>,
        generated: &GeneratedCaptures,
    ) {
        if self.functions.is_empty() {
            return;
        }
        let builder = oxc_ast::builder::AstBuilder::new(allocator);
        for statement in &mut program.body {
            let Statement::FunctionDeclaration(function) = statement else {
                continue;
            };
            let Some(owner) = function.id.as_ref().map(|id| SourceOffset(id.span.start)) else {
                continue;
            };
            let Some(Some(entries)) = self.functions.get(&owner) else {
                continue;
            };
            let Some(signature) = signatures.get(&owner) else {
                continue;
            };
            for entry in entries {
                let Some(parameter) = function.params.items.get_mut(entry.ordinal) else {
                    continue;
                };
                let Some(checked) = signature.parameters.get(entry.ordinal) else {
                    continue;
                };
                if !matches!(&parameter.pattern, BindingPattern::BindingIdentifier(binding) if binding.unstable_address() == entry.address)
                    || parameter.type_annotation.is_some()
                    || parameter.optional
                    || parameter.initializer.is_some()
                {
                    continue;
                }
                parameter.type_annotation =
                    generated.annotation(&entry.capture, checked.ty, &builder);
            }
        }
    }
}
