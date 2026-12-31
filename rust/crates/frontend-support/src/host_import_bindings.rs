//! Authenticated direct named host import bindings in a source's lexical scope.
//! Early passes know the Oxc binding before checker host reference facts are issued.
//! The fixed host module set comes from embedded declarations; later host checks
//! retain their full import policy, and the lexical binding is never a local spelling.
use oxc_ast::ast::{
    BindingIdentifier, IdentifierReference, ImportDeclarationSpecifier, Program, Statement,
};
use oxc_semantic::{Scoping, SymbolId};
use std::collections::HashSet;
use typeudon_frontend_registration::check::host;

#[derive(Default)]
pub struct HostImportBindings(HashSet<SymbolId>);

fn names_symbol(
    scoping: &Scoping,
    name: &IdentifierReference<'_>,
    contains: impl FnOnce(SymbolId) -> bool,
) -> bool {
    scoping
        .get_reference(name.reference_id())
        .symbol_id()
        .is_some_and(contains)
}

impl HostImportBindings {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn names(&self, scoping: &Scoping, name: &IdentifierReference<'_>) -> bool {
        names_symbol(scoping, name, |symbol| self.0.contains(&symbol))
    }
}

#[derive(Clone, Copy)]
pub struct HostImport {
    module: &'static str,
    exported: &'static str,
}

impl HostImport {
    pub const TYPE_UDON_BEHAVIOUR: Self = Self {
        module: "@ootr/typeudon/stubs/TypeUdonBehaviour",
        exported: "TypeUdonBehaviour",
    };
    pub const BEHAVIOUR_DECORATOR: Self = Self {
        module: "@ootr/typeudon/stubs/UdonDecorators",
        exported: "UdonBehaviour",
    };
    pub const SUB_BEHAVIOUR: Self = Self {
        module: "@ootr/typeudon/stubs/UdonDecorators",
        exported: "SubBehaviour",
    };
    pub const OWNER: Self = Self {
        module: "@ootr/typeudon/stubs/UdonDecorators",
        exported: "Owner",
    };

    fn bindings<'a, 'p>(
        self,
        program: &'p Program<'a>,
    ) -> impl Iterator<Item = &'p BindingIdentifier<'a>> {
        let declared = host(self.module);
        program
            .body
            .iter()
            .filter_map(move |statement| match statement {
                Statement::ImportDeclaration(import)
                    if declared
                        && import.source.value.as_str() == Some(self.module)
                        && !import.import_kind.is_type() =>
                {
                    import.specifiers.as_ref()
                }
                _ => None,
            })
            .flatten()
            .filter_map(move |specifier| match specifier {
                ImportDeclarationSpecifier::ImportSpecifier(specifier)
                    if !specifier.import_kind.is_type()
                        && specifier.imported.name() == self.exported =>
                {
                    Some(&specifier.local)
                }
                _ => None,
            })
    }

    /// A cheap syntactic gate before asking Oxc to build lexical binding identities.
    pub fn present(self, program: &Program<'_>) -> bool {
        self.bindings(program).next().is_some()
    }

    /// All imported aliases in an already bound program.
    pub fn symbols(self, program: &Program<'_>) -> HostImportBindings {
        HostImportBindings(
            self.bindings(program)
                .map(|binding| binding.symbol_id())
                .collect(),
        )
    }

    /// Whether the already bound reference denotes any of these imports.
    pub fn names(
        self,
        program: &Program<'_>,
        scoping: &Scoping,
        name: &IdentifierReference<'_>,
    ) -> bool {
        names_symbol(scoping, name, |symbol| {
            self.bindings(program)
                .any(|binding| binding.symbol_id() == symbol)
        })
    }
}
