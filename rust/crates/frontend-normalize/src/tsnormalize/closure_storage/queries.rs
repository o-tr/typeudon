//! Actual retained type-query and type-only alias census for closed storage.
use super::*;
use crate::check::type_projection::{
    ClosureStorageQuery, ClosureStorageTypeAlias, ClosureStorageTypeArgument,
    ClosureStorageTypeDependencyKind, ClosureStorageTypeInstantiation, ClosureStorageTypeParameter,
};

struct Alias<'a> {
    proof: &'a ClosureStorageTypeAlias,
    identity: crate::check::SourceOffset,
}

pub(super) struct Retained<'s, 'a> {
    allocator: &'a Allocator,
    source: &'a str,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    aliases: HashMap<SymbolId, Alias<'s>>,
    seen: HashMap<SymbolId, Observed>,
    by_site: HashMap<SourceSpan, SymbolId>,
    queries: HashMap<SourceSpan, &'s ClosureStorageQuery>,
    instantiations: HashMap<SourceSpan, &'s ClosureStorageTypeInstantiation>,
    parameters: HashMap<SymbolId, (&'s ClosureStorageTypeParameter, Observed)>,
    by_parameter: HashMap<SourceSpan, SymbolId>,
    exact: ExactSites,
}

impl<'s, 'a> Retained<'s, 'a> {
    pub fn new(
        allocator: &'a Allocator,
        source: &'a str,
        scoping: &'s Scoping,
        checked: &'s CheckedSource,
        queries: impl Iterator<Item = &'s ClosureStorageQuery>,
        symbols: &HashMap<SourceSpan, Option<SymbolId>>,
    ) -> Self {
        let mut this = Self {
            allocator,
            source,
            scoping,
            checked,
            aliases: HashMap::default(),
            seen: HashMap::default(),
            by_site: HashMap::default(),
            queries: HashMap::default(),
            instantiations: HashMap::default(),
            parameters: HashMap::default(),
            by_parameter: HashMap::default(),
            exact: ExactSites::default(),
        };
        for query in queries {
            this.queries.insert(query.query, query);
            for alias in &query.aliases {
                let Some(symbol) = symbols.get(&alias.declaration).copied().flatten() else {
                    continue;
                };
                let site = Site::of_oxc_ident_span(scoping.symbol_span(symbol));
                let Some(&identity) = checked.erased.type_home_declarations.get(&site) else {
                    continue;
                };
                if this
                    .aliases
                    .insert(
                        symbol,
                        Alias {
                            proof: alias,
                            identity,
                        },
                    )
                    .is_some()
                {
                    this.seen.entry(symbol).or_default().invalid = true;
                }
                this.by_site.insert(alias.declaration, symbol);
                for instantiation in &alias.instantiations {
                    if this
                        .instantiations
                        .insert(instantiation.node, instantiation)
                        .is_some()
                    {
                        this.seen.entry(symbol).or_default().invalid = true;
                    }
                }
            }
        }
        this
    }

    pub fn declaration(
        &mut self,
        declaration: &TSTypeAliasDeclaration<'a>,
        scope: Option<ScopeId>,
    ) {
        let Some(symbol) = declaration.id.symbol_id.get() else {
            return;
        };
        let Some(alias) = self.aliases.get(&symbol) else {
            return;
        };
        let proof = alias.proof;
        let mut declarations = self.scoping.symbol_declarations(symbol);
        let valid = scope == Some(self.scoping.symbol_scope_id(symbol))
            && !declaration.declare
            && source_span(declaration.id.span) == proof.declaration
            && declarations.next() == Some(declaration.node_id.get())
            && declarations.next().is_none()
            && self
                .checked
                .erased
                .type_home_declarations
                .get(&Site::of_oxc_binding(&declaration.id))
                == Some(&alias.identity)
            && source_span(declaration.type_annotation.span()) == proof.type_node
            && super::super::retained_source::annotation_matches(
                self.allocator,
                self.source,
                proof.type_node,
                &declaration.type_annotation,
            );
        let valid = valid
            && proof.conditional.as_ref().is_none_or(|condition| {
                let TSType::TSConditionalType(actual) = &declaration.type_annotation else {
                    return false;
                };
                let alternative = if source_span(actual.true_type.span()) == condition.selected {
                    &actual.false_type
                } else if source_span(actual.false_type.span()) == condition.selected {
                    &actual.true_type
                } else {
                    return false;
                };
                self.argument(&actual.check_type, &condition.check)
                    && self.argument(&actual.extends_type, &condition.extends)
                    && self.argument(alternative, &condition.alternative)
            });
        let parameters = proof.parameters.as_slice();
        let valid = valid && self.declaration_parameters(declaration, parameters);
        let seen = self.seen.entry(symbol).or_default();
        seen.invalid |= seen.declaration || !valid;
        seen.declaration = true;
    }

    fn argument(&self, actual: &TSType<'a>, proof: &ClosureStorageTypeArgument) -> bool {
        if source_span(actual.span()) != proof.span
            || !super::super::retained_source::annotation_matches(
                self.allocator,
                self.source,
                proof.span,
                actual,
            )
        {
            return false;
        }
        self.argument_dependencies(actual, proof)
    }

    fn argument_dependencies(
        &self,
        argument: &TSType<'a>,
        proof: &ClosureStorageTypeArgument,
    ) -> bool {
        struct Dependencies<'s> {
            queries: &'s [SourceSpan],
            expected: HashMap<SourceSpan, (SourceSpan, ClosureStorageTypeDependencyKind)>,
            seen: HashSet<SourceSpan>,
            scoping: &'s Scoping,
            checked: &'s CheckedSource,
            valid: bool,
        }
        impl<'a> Visit<'a> for Dependencies<'_> {
            // The enclosing retained census authenticates the query operand
            // in its actual lexical scope, independently of type-only names.
            fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
                self.valid &= self.queries.contains(&source_span(query.span));
            }
            fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
                let site = source_span(id.span);
                let valid = (|| {
                    let &(binding, kind) = self.expected.get(&site)?;
                    let r = id
                        .reference_id
                        .get()
                        .filter(|r| r.index() < self.scoping.references_len())?;
                    let semantic = self.scoping.get_reference(r);
                    let symbol = resolved_symbol(id, r, semantic.scope_id(), self.scoping)??;
                    let declared = self.scoping.symbol_span(symbol);
                    if source_span(declared) != binding
                        || !super::super::lexical_queries::type_read(semantic.flags())
                    {
                        return None;
                    }
                    // Parameters are consumed again by their complete alias
                    // declaration/use census; ordinary type homes retain their
                    // existing checked lexical identity receipt.
                    match kind {
                        ClosureStorageTypeDependencyKind::AliasParameter => {
                            (self.scoping.symbol_flags(symbol).is_type_parameter()
                                && self.scoping.symbol_declarations(symbol).count() == 1)
                                .then_some(())
                        }
                        ClosureStorageTypeDependencyKind::TypeHome => {
                            let identity = self
                                .checked
                                .erased
                                .type_home_declarations
                                .get(&Site::of_oxc_ident_span(declared))?;
                            (self
                                .checked
                                .references
                                .type_home_identities
                                .get(&Site::of_oxc_ident(id))
                                == Some(identity))
                            .then_some(())
                        }
                    }
                })()
                .is_some();
                self.valid &= valid && self.seen.insert(site);
            }
        }
        let mut dependencies = Dependencies {
            queries: &proof.queries,
            expected: proof
                .dependencies
                .iter()
                .map(|dependency| (dependency.reference, (dependency.binding, dependency.kind)))
                .collect(),
            seen: HashSet::default(),
            scoping: self.scoping,
            checked: self.checked,
            valid: true,
        };
        dependencies.visit_ts_type(argument);
        dependencies.valid
            && dependencies.expected.len() == proof.dependencies.len()
            && dependencies.seen.len() == proof.dependencies.len()
    }

    fn declaration_parameters(
        &mut self,
        declaration: &TSTypeAliasDeclaration<'a>,
        proofs: &'s [ClosureStorageTypeParameter],
    ) -> bool {
        let actual = declaration
            .type_parameters
            .as_ref()
            .map_or(&[][..], |parameters| parameters.params.as_slice());
        if actual.len() != proofs.len() {
            return false;
        }
        let mut valid = true;
        for (parameter, proof) in actual.iter().zip(proofs) {
            let Some(symbol) = parameter.name.symbol_id.get() else {
                valid = false;
                continue;
            };
            let matches =
                |actual: Option<&TSType<'a>>, expected: Option<&ClosureStorageTypeArgument>| match (
                    actual, expected,
                ) {
                    (Some(actual), Some(expected)) => self.argument(actual, expected),
                    (None, None) => true,
                    _ => false,
                };
            let parameter_valid = source_span(parameter.span) == proof.declaration
                && source_span(parameter.name.span) == proof.binding
                && self.scoping.symbol_span(symbol) == parameter.name.span
                && self.scoping.symbol_flags(symbol).is_type_parameter()
                && self.scoping.symbol_declarations(symbol).count() == 1
                && !parameter.r#in
                && !parameter.out
                && !parameter.r#const
                && matches(parameter.constraint.as_ref(), proof.constraint.as_ref())
                && matches(parameter.default.as_ref(), proof.default.as_ref());
            let seen = Observed {
                declaration: true,
                invalid: !parameter_valid,
                ..Default::default()
            };
            valid &= parameter_valid
                && self.parameters.insert(symbol, (proof, seen)).is_none()
                && self.by_parameter.insert(proof.binding, symbol).is_none();
        }
        valid
    }

    pub fn type_reference(&mut self, ty: &TSType<'a>) {
        let TSType::TSTypeReference(reference) = ty else {
            return;
        };
        let site = source_span(reference.span);
        let Some(proof) = self.instantiations.get(&site) else {
            return;
        };
        let TSTypeName::IdentifierReference(id) = &reference.type_name else {
            self.exact.record(site, false);
            return;
        };
        let actual = reference
            .type_arguments
            .as_ref()
            .map_or(&[][..], |arguments| arguments.params.as_slice());
        let valid = source_span(id.span) == proof.name
            && actual.len() == proof.arguments.len()
            && actual
                .iter()
                .zip(&proof.arguments)
                .all(|(actual, expected)| self.argument(actual, expected))
            && super::super::retained_source::annotation_matches(
                self.allocator,
                self.source,
                proof.node,
                ty,
            );
        self.exact.record(site, valid);
    }

    pub fn reference(
        &mut self,
        id: &IdentifierReference<'a>,
        reference: ReferenceId,
        scope: Option<ScopeId>,
    ) {
        let Some(symbol) = self.scoping.get_reference(reference).symbol_id() else {
            return;
        };
        if let Some((proof, seen)) = self.parameters.get_mut(&symbol) {
            let site = source_span(id.span);
            let valid = scope.is_some_and(|scope| {
                resolved_symbol(id, reference, scope, self.scoping) == Some(Some(symbol))
            }) && super::super::lexical_queries::type_read(
                self.scoping.get_reference(reference).flags(),
            ) && proof
                .references
                .binary_search_by_key(&(site.start, site.end), |span| (span.start, span.end))
                .is_ok();
            seen.invalid |= !valid || !seen.uses.insert(site) || !seen.references.insert(reference);
            return;
        }
        let Some(alias) = self.aliases.get(&symbol) else {
            return;
        };
        let site = source_span(id.span);
        let flags = self.scoping.get_reference(reference).flags();
        let valid = scope.is_some_and(|scope| {
            resolved_symbol(id, reference, scope, self.scoping) == Some(Some(symbol))
        }) && !flags.is_value()
            && flags.is_type()
            && alias
                .proof
                .references
                .binary_search_by_key(&(site.start, site.end), |site| (site.start, site.end))
                .is_ok()
            && self
                .checked
                .references
                .type_home_identities
                .get(&Site::of_oxc_ident(id))
                == Some(&alias.identity);
        let seen = self.seen.entry(symbol).or_default();
        let new_span = seen.uses.insert(site);
        let new_reference = seen.references.insert(reference);
        seen.invalid |= !valid || !new_span || !new_reference;
    }

    pub fn query(&mut self, query: &TSTypeQuery<'a>, scope: Option<ScopeId>) {
        let site = source_span(query.span);
        let Some(proof) = self.queries.get(&site) else {
            return;
        };
        let valid = (|| {
            if query.type_arguments.is_some() {
                return None;
            }
            let TSTypeQueryExprName::IdentifierReference(id) = &query.expr_name else {
                return None;
            };
            let r = id.reference_id.get()?;
            let scope = scope?;
            let symbol = resolved_symbol(id, r, scope, self.scoping)??;
            let flags = self.scoping.get_reference(r).flags();
            (source_span(id.span) == proof.operand
                && source_span(self.scoping.symbol_span(symbol)) == proof.binding
                && execution_scope(self.scoping, scope)
                    == execution_scope(self.scoping, self.scoping.symbol_scope_id(symbol))
                && super::super::lexical_queries::type_read(flags))
            .then_some(())
        })()
        .is_some();
        self.exact.record(site, valid);
    }

    pub fn authenticates(&self, queries: &[ClosureStorageQuery]) -> bool {
        queries.iter().all(|query| {
            self.exact.retains(query.query)
                && query.aliases.iter().all(|alias| {
                    let Some(&symbol) = self.by_site.get(&alias.declaration) else {
                        return false;
                    };
                    let Some(seen) = self.seen.get(&symbol) else {
                        return false;
                    };
                    seen.declaration
                        && !seen.invalid
                        && seen.uses.len() == alias.references.len()
                        && self.scoping.get_resolved_references(symbol).count()
                            == seen.references.len()
                        && alias
                            .instantiations
                            .iter()
                            .all(|reference| self.exact.retains(reference.node))
                        && alias.parameters.iter().all(|parameter| {
                            let Some(&symbol) = self.by_parameter.get(&parameter.binding) else {
                                return false;
                            };
                            let Some((_, seen)) = self.parameters.get(&symbol) else {
                                return false;
                            };
                            seen.declaration
                                && !seen.invalid
                                && seen.uses.len() == parameter.references.len()
                                && self.scoping.get_resolved_references(symbol).count()
                                    == seen.references.len()
                        })
                })
        })
    }
}

// The closure traversal rewrites runtime allocations/calls intentionally. Its
// retained type-only sites must still resolve in the resulting lexical tree.
pub(super) fn after<'s, 'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    prepared: &'s [Prepared],
) -> Option<AfterProof<'s, 'a>> {
    if prepared
        .iter()
        .all(|component| component.queries.is_empty())
    {
        return None;
    }
    let wanted = prepared
        .iter()
        .flat_map(|component| {
            component
                .queries
                .iter()
                .flat_map(|query| query.aliases.iter().map(|alias| alias.declaration))
        })
        .collect();
    let symbols = super::symbols_at(scoping, &wanted, None);
    let retained = Retained::new(
        allocator,
        program.source_text,
        scoping,
        checked,
        prepared.iter().flat_map(|component| &component.queries),
        &symbols,
    );
    let mut visitor = After {
        retained,
        scopes: std::vec::Vec::new(),
        order: ordered::Inventory::new(
            allocator,
            program.source_text,
            false,
            prepared
                .iter()
                .flat_map(|component| &component.ordered_statements),
        ),
    };
    visitor.visit_program(program);
    Some(AfterProof {
        retained: visitor.retained,
        order: visitor.order,
    })
}

pub(super) struct AfterProof<'s, 'a> {
    retained: Retained<'s, 'a>,
    order: ordered::Inventory<'a>,
}
impl AfterProof<'_, '_> {
    pub fn authenticates(&self, component: &Prepared) -> bool {
        self.retained.authenticates(&component.queries)
            && self.order.authenticates(&component.ordered_statements)
    }
}

struct After<'s, 'a> {
    retained: Retained<'s, 'a>,
    scopes: std::vec::Vec<Option<ScopeId>>,
    order: ordered::Inventory<'a>,
}
impl<'a> Visit<'a> for After<'_, 'a> {
    fn enter_scope(
        &mut self,
        _: oxc_semantic::ScopeFlags,
        scope: &std::cell::Cell<Option<ScopeId>>,
    ) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_statements(&mut self, statements: &oxc_allocator::Vec<'a, Statement<'a>>) {
        ordered::visit_statements(self, |visitor| &mut visitor.order, statements);
    }
    fn visit_ts_type_alias_declaration(&mut self, decl: &TSTypeAliasDeclaration<'a>) {
        self.retained
            .declaration(decl, self.scopes.last().copied().flatten());
        walk::walk_ts_type_alias_declaration(self, decl);
    }
    fn visit_ts_type(&mut self, ty: &TSType<'a>) {
        self.retained.type_reference(ty);
        walk::walk_ts_type(self, ty);
    }
    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        self.retained
            .query(query, self.scopes.last().copied().flatten());
        walk::walk_ts_type_query(self, query);
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if let Some(reference) = id
            .reference_id
            .get()
            .filter(|r| r.index() < self.retained.scoping.references_len())
        {
            self.retained
                .reference(id, reference, self.scopes.last().copied().flatten());
        }
    }
}
