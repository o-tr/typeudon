//! Move an authored lexical type declaration, never approximate its type with
//! a primitive or unrelated declaration. Enum value uses require initialized
//! static-member receipts; type uses require exact checker and semantic binding
//! identities, and alias dependencies must be transportable too.
use super::super::lexical_queries::{PreparedQueries, QueryProjection, type_read};
use super::*;

#[derive(Clone, Copy)]
pub(super) struct TypeReferenceReceipt {
    pub symbol: SymbolId,
    pub identity: SourceOffset,
    pub span: Span,
}

#[derive(Clone, Copy)]
pub(super) struct TypeValueReference {
    symbol: SymbolId,
    span: Span,
    proof: crate::check::RetainedTypeValueHome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StableValueHome {
    // A bare value query needs only its actual value declaration. A
    // separately checked type-space name also needs its distinct type.
    ty: Option<Span>,
    value: Span,
}

#[derive(Clone, Copy)]
struct StableRootReference {
    symbol: SymbolId,
    span: Span,
    value_home: Option<StableValueHome>,
    query: Option<Span>,
}

fn needs_root_binding_sites(finder: &Finder<'_, '_>) -> bool {
    !finder
        .checked
        .references
        .retained_type_value_homes
        .is_empty()
        || !finder.checked.references.type_query_projections.is_empty()
}

pub(super) fn record_root_binding(
    finder: &mut Finder<'_, '_>,
    symbol: SymbolId,
    identifier: &BindingIdentifier<'_>,
) {
    if needs_root_binding_sites(finder)
        && finder.scoping.symbol_scope_id(symbol) == finder.scoping.root_scope_id()
    {
        finder
            .root_binding_sites
            .entry(CheckedSite::of_oxc_binding(identifier))
            .and_modify(|entry| *entry = None)
            .or_insert(Some((symbol, identifier.span)));
    }
}

pub(super) fn has_type_reads(finder: &Finder<'_, '_>) -> bool {
    !finder.candidates.is_empty()
        && finder
            .enum_references
            .keys()
            .any(|reference| type_read(finder.scoping.get_reference(*reference).flags()))
}

/// A single checked type-only fragment. An interface may have multiple
/// fragments, all of which must be transported together.
pub(super) struct TypeOnlyFragment {
    span: Span,
    dependencies: HashSet<SymbolId>,
    fixed_references: HashMap<Span, Option<Span>>,
    queries: HashMap<Span, QueryProjection>,
}

struct Free<'s> {
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    span: Span,
    dependencies: HashSet<SymbolId>,
    fixed_references: HashMap<Span, Option<Span>>,
    queries: HashMap<Span, QueryProjection>,
    valid: bool,
}

impl Free<'_> {
    fn query(&self, query: &TSTypeQuery<'_>) -> Option<QueryProjection> {
        let proof = QueryProjection::prove(query, self.checked, self.scoping)?;
        let binding = self.scoping.symbol_span(proof.symbol);
        (self.scoping.symbol_scope_id(proof.symbol) != self.scoping.root_scope_id()
            && !(self.span.start <= binding.start && binding.end <= self.span.end))
            .then_some(proof)
    }
}

impl<'a> Visit<'a> for Free<'_> {
    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        if let Some(proof) = self.query(query) {
            self.valid &= self.queries.insert(query.span, proof).is_none();
        } else {
            walk::walk_ts_type_query(self, query);
        }
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let Some(reference) = identifier.reference_id.get() else {
            self.valid = false;
            return;
        };
        let reference = self.scoping.get_reference(reference);
        let Some(symbol) = reference.symbol_id() else {
            self.valid &= self
                .fixed_references
                .insert(identifier.span, None)
                .is_none();
            return;
        };
        let binding = self.scoping.symbol_span(symbol);
        if self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id()
            || (self.span.start <= binding.start && binding.end <= self.span.end)
        {
            self.valid &= self
                .fixed_references
                .insert(identifier.span, Some(binding))
                .is_none();
            return;
        }
        let flags = self.scoping.symbol_flags(symbol);
        if type_read(reference.flags())
            && flags.intersects(
                SymbolFlags::TypeAlias
                    | SymbolFlags::Interface
                    | SymbolFlags::RegularEnum
                    | SymbolFlags::ConstEnum,
            )
        {
            self.dependencies.insert(symbol);
        } else {
            self.valid = false;
        }
    }
}

fn record_fragment<'a>(
    finder: &mut Finder<'_, 'a>,
    id: &BindingIdentifier<'a>,
    span: Span,
    declare: bool,
    visit: impl FnOnce(&mut Free<'_>),
) {
    let Some(symbol) = id.symbol_id.get() else {
        return;
    };
    let scoping = finder.scoping;
    let scope = scoping.symbol_scope_id(symbol);
    if scope == scoping.root_scope_id() {
        if !declare && needs_root_binding_sites(finder) {
            finder
                .root_type_sites
                .insert(CheckedSite::of_oxc_binding(id));
        }
        return;
    }
    // Namespace-owned type declarations can have qualified uses that are not
    // references to this lexical symbol. They require their own complete proof.
    if scoping.scope_flags(scope).is_ts_module_block() {
        finder.invalid_type_homes.insert(symbol);
        return;
    }
    let facts = &finder.checked.erased.type_home_declarations;
    let identity = facts.get(&CheckedSite::of_oxc_binding(id));
    if declare
        || identity.is_none()
        || identity != facts.get(&CheckedSite::of_oxc_ident_span(scoping.symbol_span(symbol)))
    {
        finder.invalid_type_homes.insert(symbol);
        return;
    }
    let mut free = Free {
        scoping,
        checked: finder.checked,
        span,
        dependencies: HashSet::default(),
        fixed_references: HashMap::default(),
        queries: HashMap::default(),
        valid: true,
    };
    visit(&mut free);
    if free.valid {
        finder
            .type_home_declarations
            .entry(symbol)
            .or_default()
            .push(TypeOnlyFragment {
                span,
                dependencies: free.dependencies,
                fixed_references: free.fixed_references,
                queries: free.queries,
            });
    } else {
        finder.invalid_type_homes.insert(symbol);
    }
}

pub(super) fn record_alias<'a>(
    finder: &mut Finder<'_, 'a>,
    declaration: &TSTypeAliasDeclaration<'a>,
) {
    record_fragment(
        finder,
        &declaration.id,
        declaration.span,
        declaration.declare,
        |free| free.visit_ts_type_alias_declaration(declaration),
    );
}

pub(super) fn record_interface<'a>(
    finder: &mut Finder<'_, 'a>,
    declaration: &TSInterfaceDeclaration<'a>,
) {
    record_fragment(
        finder,
        &declaration.id,
        declaration.span,
        declaration.declare,
        |free| free.visit_ts_interface_declaration(declaration),
    );
}

pub(super) fn record_type_home_reference(
    finder: &mut Finder<'_, '_>,
    identifier: &IdentifierReference<'_>,
) {
    let Some(reference) = identifier.reference_id.get() else {
        return;
    };
    let Some(symbol) = finder.scoping.get_reference(reference).symbol_id() else {
        return;
    };
    if let Some(&proof) = finder
        .checked
        .references
        .retained_type_value_homes
        .get(&CheckedSite::of_oxc_ident(identifier))
        && !finder.ambiguous_type_homes.contains(&reference)
        && finder
            .type_value_references
            .insert(
                reference,
                TypeValueReference {
                    symbol,
                    span: identifier.span,
                    proof,
                },
            )
            .is_some()
    {
        finder.type_value_references.remove(&reference);
        finder.ambiguous_type_homes.insert(reference);
    }
    let Some((_, _, identity)) = super::super::retained_source::type_home_reference(
        finder.checked,
        finder.scoping,
        identifier,
    ) else {
        return;
    };
    if !finder.ambiguous_type_homes.contains(&reference)
        && finder
            .type_home_references
            .insert(
                reference,
                TypeReferenceReceipt {
                    symbol,
                    identity,
                    span: identifier.span,
                },
            )
            .is_some()
    {
        finder.type_home_references.remove(&reference);
        finder.ambiguous_type_homes.insert(reference);
    }
}

/// Bind both actual declaration sites of the checker pair to the same
/// unchanged root semantic symbol. The type declaration must really be a
/// type-only AST fragment, not whichever declaration is primary in Oxc.
fn stable_type_value_references<'s>(
    finder: &'s Finder<'_, '_>,
) -> impl Iterator<Item = (ReferenceId, StableRootReference)> + 's {
    finder
        .type_value_references
        .iter()
        .filter_map(|(&reference, receipt)| {
            let scoping = finder.scoping;
            let symbol = receipt.symbol;
            let (type_symbol, ty) = finder
                .root_binding_sites
                .get(&receipt.proof.type_binding)
                .copied()
                .flatten()?;
            let (value_symbol, value) = finder
                .root_binding_sites
                .get(&receipt.proof.value_binding)
                .copied()
                .flatten()?;
            (super::super::retained_source::same_type_value_symbol(
                symbol,
                Some(type_symbol),
                Some(value_symbol),
            ) && scoping.symbol_scope_id(symbol) == scoping.root_scope_id()
                && scoping.symbol_declarations(symbol).count() == 2
                && type_read(scoping.get_reference(reference).flags())
                && finder.root_type_sites.contains(&receipt.proof.type_binding)
                && !finder
                    .root_type_sites
                    .contains(&receipt.proof.value_binding)
                && ty != value)
                .then_some((
                    reference,
                    StableRootReference {
                        symbol,
                        span: receipt.span,
                        value_home: Some(StableValueHome {
                            ty: Some(ty),
                            value,
                        }),
                        query: None,
                    },
                ))
        })
}

/// The ordinary authored query proof, resolved at the exact root value
/// declaration, not the primary span of a possible same-name type symbol.
fn stable_root_queries<'s>(
    finder: &'s Finder<'_, '_>,
) -> impl Iterator<Item = (ReferenceId, StableRootReference)> + 's {
    finder
        .type_queries
        .root_occurrences(finder.scoping)
        .filter_map(|(query, proof)| {
            let (symbol, value) = finder
                .root_binding_sites
                .get(&proof.binding)
                .copied()
                .flatten()?;
            (symbol == proof.symbol && !finder.root_type_sites.contains(&proof.binding)).then_some(
                (
                    proof.reference,
                    StableRootReference {
                        symbol,
                        span: proof.operand,
                        value_home: Some(StableValueHome { ty: None, value }),
                        query: Some(query),
                    },
                ),
            )
        })
}

struct Home {
    symbol: SymbolId,
    name: String,
    qualified: bool,
    type_only: bool,
    dependencies: HashSet<SymbolId>,
    fixed_references: HashMap<Span, Option<Span>>,
    queries: HashMap<Span, QueryProjection>,
    declaration_binding: Span,
    declarations: std::vec::Vec<Span>,
    references: HashMap<ReferenceId, (Span, bool)>,
}

#[derive(Default)]
pub(super) struct Homes {
    homes: std::vec::Vec<Home>,
    stable: HashMap<ReferenceId, StableRootReference>,
}

impl Homes {
    pub(super) fn prove(finder: &Finder<'_, '_>) -> Self {
        let scoping = finder.scoping;
        let candidate_scopes: HashSet<_> = finder
            .candidates
            .iter()
            .map(|candidate| candidate.scope)
            .collect();
        let crosses = |references: &HashMap<ReferenceId, TypeReferenceReceipt>| {
            references
                .iter()
                .filter(|(reference, proof)| {
                    let reference = scoping.get_reference(**reference);
                    type_read(reference.flags())
                        && scoping.scope_ancestors(reference.scope_id()).any(|scope| {
                            candidate_scopes.contains(&scope)
                                && !scoping
                                    .scope_ancestors(scoping.symbol_scope_id(proof.symbol))
                                    .any(|ancestor| ancestor == scope)
                        })
                })
                .map(|(_, proof)| proof.symbol)
                .collect::<HashSet<_>>()
        };
        let mut candidates = crosses(&finder.enum_references);
        let mut type_candidates = crosses(&finder.type_home_references);
        // Root type-only bindings already have their final home. They are
        // authenticated by the same checked declaration identity, but must
        // never enter movement/dependency selection.
        type_candidates
            .retain(|symbol| scoping.symbol_scope_id(*symbol) != scoping.root_scope_id());
        let mut pending: std::vec::Vec<_> = type_candidates.iter().copied().collect();
        while let Some(symbol) = pending.pop() {
            if let Some(fragments) = finder.type_home_declarations.get(&symbol) {
                for &dependency in fragments
                    .iter()
                    .flat_map(|fragment| fragment.dependencies.iter())
                {
                    if finder.enum_fragments.contains_key(&dependency) {
                        candidates.insert(dependency);
                    } else if type_candidates.insert(dependency) {
                        pending.push(dependency);
                    }
                }
            }
        }
        // Enum declared names participate in TypeScript's nominal compatibility.
        // Renaming to a fresh name changes that relation, even if every value agrees.
        let mut names = HashMap::<_, usize>::default();
        for symbol in &candidates {
            *names.entry(scoping.symbol_name(*symbol)).or_default() += 1;
        }
        let mut homes = std::vec::Vec::new();
        for symbol in candidates {
            let name = scoping.symbol_name(symbol);
            let Some(parent) = scoping.scope_parent_id(scoping.symbol_scope_id(symbol)) else {
                continue;
            };
            let qualified = names.get(name) != Some(&1)
                || scoping.find_binding(parent, name.into()).is_some()
                || scoping.root_unresolved_references().contains_key(name);
            let Some(fragments) = finder.enum_fragments.get(&symbol) else {
                continue;
            };
            if fragments.is_empty()
                || fragments.len() != scoping.symbol_declarations(symbol).count()
            {
                continue;
            }
            let Some(identity) = finder
                .checked
                .erased
                .enum_declarations
                .get(&CheckedSite::of_oxc_ident_span(scoping.symbol_span(symbol)))
            else {
                continue;
            };
            if !finder
                .enum_inventory
                .as_ref()
                .is_some_and(|inventory| inventory.contains(*identity))
            {
                continue;
            }
            let references = scoping.get_resolved_reference_ids(symbol);
            let authenticated = references
                .iter()
                .map(|reference| {
                    let proof = finder.enum_references.get(reference)?;
                    if proof.symbol != symbol || proof.identity != *identity {
                        return None;
                    }
                    let flags = scoping.get_reference(*reference).flags();
                    let initialized_member =
                        finder
                            .erased_reads
                            .get(reference)
                            .is_some_and(|(_, proof)| {
                                matches!(proof, super::super::enums::DirectRead::Static(_))
                            });
                    (type_read(flags)
                        || (initialized_member
                            && !flags.is_write()
                            && !flags.is_member_write_target()))
                    .then_some((*reference, (proof.span, type_read(flags))))
                })
                .collect::<Option<HashMap<_, _>>>();
            if let Some(references) = authenticated
                && references
                    .values()
                    .map(|(span, _)| *span)
                    .collect::<HashSet<_>>()
                    .len()
                    == references.len()
            {
                homes.push(Home {
                    symbol,
                    name: name.to_owned(),
                    qualified,
                    type_only: false,
                    dependencies: HashSet::default(),
                    fixed_references: HashMap::default(),
                    queries: HashMap::default(),
                    declaration_binding: scoping.symbol_span(symbol),
                    declarations: fragments.iter().map(|fragment| fragment.span).collect(),
                    references,
                });
            }
        }
        for (&symbol, fragments) in &finder.type_home_declarations {
            if !type_candidates.contains(&symbol)
                || finder.invalid_type_homes.contains(&symbol)
                || fragments.len() != scoping.symbol_declarations(symbol).count()
            {
                continue;
            }
            let mut declarations: std::vec::Vec<_> =
                fragments.iter().map(|fragment| fragment.span).collect();
            declarations.sort_by_key(|span| span.start);
            if declarations
                .windows(2)
                .any(|pair| pair[0].end > pair[1].start)
            {
                continue;
            }
            let mut fixed_references = HashMap::default();
            let mut queries = HashMap::default();
            let mut unique = true;
            for fragment in fragments {
                for (&span, &binding) in &fragment.fixed_references {
                    unique &= fixed_references.insert(span, binding).is_none();
                }
                for (&span, query) in &fragment.queries {
                    unique &= queries.insert(span, query.clone()).is_none();
                }
            }
            if !unique {
                continue;
            }
            let Some(identity) = finder
                .checked
                .erased
                .type_home_declarations
                .get(&CheckedSite::of_oxc_ident_span(scoping.symbol_span(symbol)))
            else {
                continue;
            };
            let references = scoping
                .get_resolved_reference_ids(symbol)
                .iter()
                .map(|reference| {
                    let proof = finder.type_home_references.get(reference)?;
                    (proof.symbol == symbol
                        && proof.identity == *identity
                        && type_read(scoping.get_reference(*reference).flags()))
                    .then_some((*reference, (proof.span, true)))
                })
                .collect::<Option<HashMap<_, _>>>();
            if let Some(references) = references
                && references
                    .values()
                    .map(|(span, _)| *span)
                    .collect::<HashSet<_>>()
                    .len()
                    == references.len()
            {
                homes.push(Home {
                    symbol,
                    name: scoping.symbol_name(symbol).to_owned(),
                    qualified: false,
                    type_only: true,
                    dependencies: fragments
                        .iter()
                        .flat_map(|fragment| fragment.dependencies.iter().copied())
                        .collect(),
                    fixed_references,
                    queries,
                    declaration_binding: scoping.symbol_span(symbol),
                    declarations,
                    references,
                });
            }
        }
        // A missing dependency invalidates every home relying on it (including cycles
        // which have an external unproved dependency). Closed recursive sets are valid.
        let available: HashSet<_> = homes.iter().map(|home| home.symbol).collect();
        let mut reverse = HashMap::<_, std::vec::Vec<_>>::default();
        let mut invalid = HashSet::default();
        for home in &homes {
            for &dependency in &home.dependencies {
                reverse.entry(dependency).or_default().push(home.symbol);
                if !available.contains(&dependency) {
                    invalid.insert(home.symbol);
                }
            }
        }
        let mut pending: std::vec::Vec<_> = invalid.iter().copied().collect();
        while let Some(symbol) = pending.pop() {
            if let Some(dependents) = reverse.get(&symbol) {
                for &dependent in dependents {
                    if invalid.insert(dependent) {
                        pending.push(dependent);
                    }
                }
            }
        }
        homes.retain(|home| !invalid.contains(&home.symbol));
        // Names and fragments have a stable source order, independently of symbol-map iteration.
        homes.sort_by_key(|home| home.declarations[0].start);
        let mut stable: HashMap<_, _> = finder
            .type_home_references
            .iter()
            .filter_map(|(&reference, &proof)| {
                (scoping.symbol_scope_id(proof.symbol) == scoping.root_scope_id()
                    && type_read(scoping.get_reference(reference).flags()))
                .then_some((
                    reference,
                    StableRootReference {
                        symbol: proof.symbol,
                        span: proof.span,
                        value_home: None,
                        query: None,
                    },
                ))
            })
            .collect();
        stable.extend(stable_type_value_references(finder));
        stable.extend(stable_root_queries(finder));
        Self { homes, stable }
    }

    pub(super) fn include_dependencies(&self, selected: &mut HashSet<SymbolId>) {
        let by_symbol: HashMap<_, _> = self.homes.iter().map(|home| (home.symbol, home)).collect();
        let mut pending: std::vec::Vec<_> = selected.iter().copied().collect();
        while let Some(symbol) = pending.pop() {
            if let Some(home) = by_symbol.get(&symbol) {
                for &dependency in &home.dependencies {
                    if selected.insert(dependency) {
                        pending.push(dependency);
                    }
                }
            }
        }
    }

    pub(super) fn references(&self) -> impl Iterator<Item = (ReferenceId, SymbolId)> + '_ {
        self.homes.iter().flat_map(|home| {
            home.references
                .keys()
                .map(move |reference| (*reference, home.symbol))
        })
    }

    /// The actual affected generated functions must not move another local
    /// type declaration which has no transport proof of its own.
    pub(super) fn validate_surface(
        &self,
        finder: &Finder<'_, '_>,
        selected: &HashSet<SymbolId>,
        affected: &HashSet<SymbolId>,
        direct_queries: &HashMap<Span, QueryProjection>,
    ) -> anyhow::Result<()> {
        if affected.is_empty() {
            return Ok(());
        }
        if finder.candidates.iter().any(|candidate| {
            affected.contains(&candidate.symbol)
                && candidate.binding.is_some_and(|(_, contextual)| contextual)
        }) {
            typeudon_hir::bail_unsupported!(
                "a direct nominal enum home requires proof for its authored contextual signature"
            );
        }
        let scoping = finder.scoping;
        let scopes: HashSet<_> = finder
            .candidates
            .iter()
            .filter(|candidate| affected.contains(&candidate.symbol))
            .map(|candidate| candidate.scope)
            .collect();
        // A source enum may also be observed from a held function or a
        // declaration left in its original home. Moving that enum would change
        // the other function's independent normalization contract.
        use typeudon_frontend_registration::statement_order::execution_scope;
        let mut type_spans: std::vec::Vec<_> = self
            .homes
            .iter()
            .filter(|home| home.type_only && selected.contains(&home.symbol))
            .flat_map(|home| home.declarations.iter().map(move |span| (*span, home)))
            .collect();
        type_spans.sort_by_key(|(span, _)| span.start);
        for home in self
            .homes
            .iter()
            .filter(|home| !home.type_only && selected.contains(&home.symbol))
        {
            let declaration = execution_scope(scoping, scoping.symbol_scope_id(home.symbol));
            if home.references.keys().any(|reference| {
                let execution =
                    execution_scope(scoping, scoping.get_reference(*reference).scope_id());
                execution != declaration
                    && !scopes.contains(&execution)
                    && !(home.references[reference].1
                        && type_spans
                            .partition_point(|(span, _)| {
                                span.start <= home.references[reference].0.start
                            })
                            .checked_sub(1)
                            .and_then(|index| type_spans.get(index))
                            .is_some_and(|(span, type_home)| {
                                span.end >= home.references[reference].0.end
                                    && type_home.dependencies.contains(&home.symbol)
                            }))
            }) {
                typeudon_hir::bail_unsupported!(
                    "a direct nominal enum home requires proof for another function execution"
                );
            }
        }

        let projected_queries: HashSet<_> = self
            .homes
            .iter()
            .filter(|home| selected.contains(&home.symbol))
            .flat_map(|home| home.queries.values().map(|query| query.reference))
            .chain(direct_queries.values().map(|query| query.reference))
            .collect();
        for read in &finder.reads {
            let reference = scoping.get_reference(read.reference);
            let declared = scoping.symbol_scope_id(read.symbol);
            if type_read(reference.flags())
                && declared != scoping.root_scope_id()
                && !selected.contains(&read.symbol)
                && !projected_queries.contains(&read.reference)
                && scoping.scope_ancestors(reference.scope_id()).any(|scope| {
                    scopes.contains(&scope)
                        && !scoping
                            .scope_ancestors(declared)
                            .any(|ancestor| ancestor == scope)
                })
            {
                typeudon_hir::bail_unsupported!(
                    "a direct nominal enum home requires proof for another lexical type reference"
                );
            }
        }
        Ok(())
    }

    pub(super) fn select<'a>(
        self,
        selected: &HashSet<SymbolId>,
        mut queries: HashMap<Span, QueryProjection>,
    ) -> anyhow::Result<Prepared<'a>> {
        let homes: std::vec::Vec<_> = self
            .homes
            .into_iter()
            .filter(|home| selected.contains(&home.symbol))
            .collect();
        let mut type_spans: std::vec::Vec<_> = homes
            .iter()
            .filter(|home| home.type_only)
            .flat_map(|home| home.declarations.iter().copied())
            .collect();
        type_spans.sort_by_key(|span| span.start);
        for home in &homes {
            for (&span, proof) in &home.queries {
                if let Some(existing) = queries.insert(span, proof.clone())
                    && existing != *proof
                {
                    typeudon_hir::bail_unsupported!(
                        "a lexical type query has conflicting projection receipts"
                    );
                }
            }
        }
        Ok(Prepared {
            declarations: homes
                .iter()
                .flat_map(|home| {
                    home.declarations
                        .iter()
                        .map(move |span| (*span, home.symbol))
                })
                .collect(),
            references: homes
                .iter()
                .flat_map(|home| {
                    home.references
                        .iter()
                        .map(move |(reference, (span, _))| (*reference, (home.symbol, *span)))
                })
                .collect(),
            names: homes
                .iter()
                .map(|home| {
                    (
                        home.symbol,
                        HomeName {
                            original: home.name.clone(),
                            internal: home.name.clone(),
                            qualified: home.qualified,
                            type_only: home.type_only,
                        },
                    )
                })
                .collect(),
            qualified: homes
                .iter()
                .filter(|home| home.qualified)
                .map(|home| {
                    (
                        home.symbol,
                        super::super::nominal_enum_output::QualifiedHome {
                            binding: home.declaration_binding,
                            fragments: home.declarations.clone(),
                            original: home.name.clone(),
                            internal: String::new(),
                        },
                    )
                })
                .collect(),
            rebound: homes
                .iter()
                .flat_map(|home| {
                    let type_spans = &type_spans;
                    home.references.values().map(move |(span, type_only)| {
                        let optional = *type_only
                            && !type_spans
                                .partition_point(|declaration| declaration.start <= span.start)
                                .checked_sub(1)
                                .and_then(|index| type_spans.get(index))
                                .is_some_and(|declaration| span.end <= declaration.end);
                        (*span, (home.declaration_binding, optional))
                    })
                })
                .collect(),
            queries: PreparedQueries::new(queries),
            fixed_references: homes
                .iter()
                .flat_map(|home| {
                    home.fixed_references
                        .iter()
                        .map(|(span, binding)| (*span, *binding))
                })
                .collect(),
            retained_types: HashSet::default(),
            stable: self.stable,
            stable_pairs: HashMap::default(),
            moved: std::vec::Vec::new(),
        })
    }
}

pub(super) struct ReboundHomes {
    fixed_references: HashMap<Span, Option<Span>>,
    references: HashMap<Span, (Span, bool)>,
    stable_pairs: HashMap<Span, StableValueHome>,
}

impl ReboundHomes {
    pub(super) fn verify<'a>(self, program: &Program<'a>, scoping: &Scoping) -> anyhow::Result<()> {
        if self.references.is_empty() && self.fixed_references.is_empty() {
            return Ok(());
        }
        struct Verify<'s> {
            references: HashMap<Span, (Span, bool)>,
            fixed_references: HashMap<Span, Option<Span>>,
            scoping: &'s Scoping,
            seen: HashSet<Span>,
            pairs: HashMap<Span, StableValueHome>,
            pair_symbols: HashMap<Span, SymbolId>,
            pair_bindings: HashMap<Span, Option<SymbolId>>,
            pair_types: HashSet<Span>,
            failed: bool,
        }
        impl<'a> Visit<'a> for Verify<'_> {
            fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
                let moved = self.references.get(&identifier.span);
                let fixed = self.fixed_references.get(&identifier.span);
                if moved.is_none() && fixed.is_none() {
                    return;
                }
                self.failed |= !self.seen.insert(identifier.span);
                let Some(reference) = identifier.reference_id.get() else {
                    self.failed = true;
                    return;
                };
                let semantic = self.scoping.get_reference(reference);
                let symbol = semantic.symbol_id();
                if self.pairs.contains_key(&identifier.span) {
                    if let Some(symbol) = symbol.filter(|_| type_read(semantic.flags())) {
                        self.failed |= self.pair_symbols.insert(identifier.span, symbol).is_some();
                    } else {
                        self.failed = true;
                    }
                }
                if let Some(&(binding, _)) = moved {
                    self.failed |= !symbol.is_some_and(|symbol| {
                        self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id()
                            && self.scoping.symbol_span(symbol) == binding
                    });
                }
                if let Some(binding) = fixed {
                    self.failed |=
                        *binding != symbol.map(|symbol| self.scoping.symbol_span(symbol));
                }
            }
            fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
                if let Some(slot) = self.pair_bindings.get_mut(&identifier.span) {
                    let symbol = identifier.symbol_id.get().filter(|symbol| {
                        self.scoping.symbol_scope_id(*symbol) == self.scoping.root_scope_id()
                    });
                    self.failed |= slot.is_some() || symbol.is_none();
                    *slot = symbol;
                }
            }
            fn visit_ts_type_alias_declaration(
                &mut self,
                declaration: &TSTypeAliasDeclaration<'a>,
            ) {
                if !declaration.declare && self.pair_bindings.contains_key(&declaration.id.span) {
                    self.pair_types.insert(declaration.id.span);
                }
                walk::walk_ts_type_alias_declaration(self, declaration);
            }
            fn visit_ts_interface_declaration(&mut self, declaration: &TSInterfaceDeclaration<'a>) {
                if !declaration.declare && self.pair_bindings.contains_key(&declaration.id.span) {
                    self.pair_types.insert(declaration.id.span);
                }
                walk::walk_ts_interface_declaration(self, declaration);
            }
        }
        let pair_bindings = self
            .stable_pairs
            .values()
            .flat_map(|home| {
                home.ty
                    .into_iter()
                    .chain([home.value])
                    .map(|span| (span, None))
            })
            .collect();
        let mut verify = Verify {
            references: self.references,
            fixed_references: self.fixed_references,
            scoping,
            seen: HashSet::default(),
            pairs: self.stable_pairs,
            pair_symbols: HashMap::default(),
            pair_bindings,
            pair_types: HashSet::default(),
            failed: false,
        };
        verify.visit_program(program);
        // Authored type-only references can disappear when a lifted variable declaration
        // is removed, but every remaining reference must still bind the exact same declaration.
        if verify.failed
            || verify.pairs.iter().any(|(reference, pair)| {
                let symbol = verify.pair_symbols.get(reference).copied();
                symbol.is_none()
                    || verify.pair_bindings.get(&pair.value).copied().flatten() != symbol
                    || verify.pair_types.contains(&pair.value)
                    || pair.ty.is_some_and(|ty| {
                        verify.pair_bindings.get(&ty).copied().flatten() != symbol
                            || !verify.pair_types.contains(&ty)
                    })
            })
            || verify
                .fixed_references
                .keys()
                .any(|span| !verify.seen.contains(span))
            || verify
                .references
                .iter()
                .any(|(span, (_, type_only))| !type_only && !verify.seen.contains(span))
        {
            typeudon_hir::bail_unsupported!(
                "a transported lexical type reference did not bind its original declaration"
            );
        }
        Ok(())
    }
}

struct HomeName {
    original: String,
    internal: String,
    qualified: bool,
    type_only: bool,
}

pub(super) struct Prepared<'a> {
    names: HashMap<SymbolId, HomeName>,
    qualified: std::vec::Vec<(SymbolId, super::super::nominal_enum_output::QualifiedHome)>,
    rebound: HashMap<Span, (Span, bool)>,
    fixed_references: HashMap<Span, Option<Span>>,
    queries: PreparedQueries,
    declarations: HashMap<Span, SymbolId>,
    references: HashMap<ReferenceId, (SymbolId, Span)>,
    retained_types: HashSet<ReferenceId>,
    stable: HashMap<ReferenceId, StableRootReference>,
    stable_pairs: HashMap<Span, StableValueHome>,
    moved: std::vec::Vec<Statement<'a>>,
}

impl<'a> Prepared<'a> {
    pub(super) fn name_all(&mut self, ctx: &mut TraverseCtx<'a, ()>) {
        // Order fresh type-only homes by original declaration, not hash iteration.
        let mut type_declarations: std::vec::Vec<_> = self
            .declarations
            .iter()
            .filter(|(_, symbol)| self.names[symbol].type_only)
            .map(|(span, symbol)| (*span, *symbol))
            .collect();
        type_declarations.sort_by_key(|(span, _)| span.start);
        let mut named = HashSet::default();
        for (_, symbol) in type_declarations {
            if !named.insert(symbol) {
                continue;
            }
            self.names
                .get_mut(&symbol)
                .expect("type-only home")
                .internal = ctx.generate_uid_name("lexical_type").as_str().to_owned();
        }
        for (symbol, home) in &mut self.qualified {
            let internal = ctx.generate_uid_name("lexical_enum").as_str().to_owned();
            self.names.get_mut(symbol).expect("qualified home").internal = internal.clone();
            home.internal = internal;
        }
    }

    pub(super) fn consume_reference(
        &mut self,
        identifier: &mut IdentifierReference<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) {
        let Some(reference) = identifier.reference_id.get() else {
            return;
        };
        let Some(&(symbol, span)) = self.references.get(&reference) else {
            return;
        };
        if identifier.span == span
            && ctx.scoping().get_reference(reference).symbol_id() == Some(symbol)
            && identifier.name.as_str() == self.names[&symbol].original
        {
            let name = &self.names[&symbol];
            if name.qualified || name.type_only {
                identifier.name = ctx.allocator().alloc_str(&name.internal).into();
            }
            if type_read(ctx.scoping().get_reference(reference).flags()) {
                self.retained_types.insert(reference);
            }
            self.references.remove(&reference);
        }
    }

    /// Preserve the original return annotation when it refers to a moved
    /// nominal declaration. Inference may widen an enum member to the enum.
    pub(super) fn retains_type(
        &mut self,
        annotation: &TSTypeAnnotation<'a>,
        source: &str,
        ctx: &TraverseCtx<'a, ()>,
    ) -> bool {
        struct Consumed<'s> {
            references: &'s HashSet<ReferenceId>,
            seen: bool,
        }
        impl<'a> Visit<'a> for Consumed<'_> {
            fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
                self.seen |= identifier
                    .reference_id
                    .get()
                    .is_some_and(|reference| self.references.contains(&reference));
            }
        }
        let mut consumed = Consumed {
            references: &self.retained_types,
            seen: false,
        };
        consumed.visit_ts_type_annotation(annotation);
        consumed.seen
            || self.queries.retains_type(annotation)
            || self.retains_stable_type(annotation, source, ctx)
    }

    /// A name-dependent retained annotation can stay in the generated module
    /// helper when every identifier still names its exact source type-only
    /// root declaration. Do not retain an annotation merely because one of
    /// its names is stable: another name might have a different lexical home.
    fn retains_stable_type(
        &mut self,
        annotation: &TSTypeAnnotation<'a>,
        source: &str,
        ctx: &TraverseCtx<'a, ()>,
    ) -> bool {
        struct Stable<'s, 'a> {
            references: &'s HashMap<ReferenceId, StableRootReference>,
            scoping: &'s Scoping,
            source: &'s str,
            allocator: &'a Allocator,
            query: Option<Span>,
            bindings: HashMap<Span, (Span, Option<StableValueHome>)>,
            valid: bool,
        }
        impl<'a> Visit<'a> for Stable<'_, 'a> {
            fn visit_ts_type(&mut self, ty: &TSType<'a>) {
                if let TSType::TSTypeQuery(query) = ty {
                    let Some(operand) = super::super::lexical_queries::query_root(query) else {
                        self.valid = false;
                        return;
                    };
                    // The entire actual qualified query must be the checked
                    // authored occurrence, not only its leftmost identifier.
                    self.valid &= query.type_arguments.is_none()
                        && super::super::retained_source::annotation_matches(
                            self.allocator,
                            self.source,
                            crate::check::SourceSpan {
                                start: query.span.start,
                                end: query.span.end,
                            },
                            ty,
                        );
                    self.query = Some(query.span);
                    self.visit_identifier_reference(operand);
                    self.query = None;
                } else {
                    walk::walk_ts_type(self, ty);
                }
            }
            fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
                let Some(reference) = identifier.reference_id.get() else {
                    self.valid = false;
                    return;
                };
                let Some(proof) = self.references.get(&reference) else {
                    self.valid = false;
                    return;
                };
                let reference = self.scoping.get_reference(reference);
                let symbol = proof.symbol;
                self.valid &= proof.span == identifier.span
                    && proof.query == self.query
                    && reference.symbol_id() == Some(symbol)
                    && type_read(reference.flags())
                    && self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id()
                    && self.scoping.symbol_name(symbol) == identifier.name.as_str()
                    && self
                        .bindings
                        .insert(
                            proof.span,
                            (self.scoping.symbol_span(symbol), proof.value_home),
                        )
                        .is_none();
            }
        }
        let mut stable = Stable {
            references: &self.stable,
            scoping: ctx.scoping(),
            source,
            allocator: ctx.allocator(),
            query: None,
            bindings: HashMap::default(),
            valid: true,
        };
        stable.visit_ts_type_annotation(annotation);
        if !stable.valid
            || stable.bindings.is_empty()
            || stable.bindings.iter().any(|(span, (binding, pair))| {
                self.rebound
                    .get(span)
                    .is_some_and(|(previous, _)| previous != binding)
                    || self
                        .stable_pairs
                        .get(span)
                        .is_some_and(|previous| Some(*previous) != *pair)
            })
        {
            return false;
        }
        // The actual retained references must be present and bind to their
        // original home after rebuilding semantic scopes, just like moved
        // lexical declarations; they are not optional erased annotations.
        for (span, (binding, pair)) in stable.bindings {
            self.rebound.insert(span, (binding, false));
            if let Some(pair) = pair {
                self.stable_pairs.insert(span, pair);
            }
        }
        true
    }

    pub(super) fn name_declaration(
        &self,
        declaration: &mut TSEnumDeclaration<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) {
        if let Some(symbol) = self.declarations.get(&declaration.span)
            && declaration.id.symbol_id.get() == Some(*symbol)
        {
            let name = &self.names[symbol];
            if name.qualified && declaration.id.name.as_str() == name.original {
                declaration.id.name = ctx.allocator().alloc_str(&name.internal).into();
            }
        }
    }

    pub(super) fn name_type_declaration(
        &self,
        span: Span,
        id: &mut BindingIdentifier<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) {
        if let Some(symbol) = self.declarations.get(&span)
            && id.symbol_id.get() == Some(*symbol)
        {
            let name = &self.names[symbol];
            if name.type_only && id.name.as_str() == name.original {
                id.name = ctx.allocator().alloc_str(&name.internal).into();
            }
        }
    }

    pub(super) fn consume_query(&mut self, ty: &mut TSType<'a>, ctx: &TraverseCtx<'a, ()>) {
        self.queries.consume(ty, ctx);
    }

    pub(super) fn take(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        position: usize,
    ) -> bool {
        let (span, id) = match &statements[position] {
            Statement::TSEnumDeclaration(declaration) => (declaration.span, &declaration.id),
            Statement::TSTypeAliasDeclaration(declaration) => (declaration.span, &declaration.id),
            Statement::TSInterfaceDeclaration(declaration) => (declaration.span, &declaration.id),
            _ => return false,
        };
        let Some(symbol) = self.declarations.get(&span) else {
            return false;
        };
        if id.symbol_id.get() != Some(*symbol) || id.name.as_str() != self.names[symbol].internal {
            return false;
        }
        self.declarations.remove(&span);
        self.moved.push(statements.remove(position));
        true
    }

    pub(super) fn finish(
        mut self,
    ) -> anyhow::Result<(
        std::vec::Vec<Statement<'a>>,
        ReboundHomes,
        std::vec::Vec<super::super::nominal_enum_output::QualifiedHome>,
    )> {
        if !self.references.is_empty() || !self.declarations.is_empty() {
            typeudon_hir::bail_unsupported!(
                "a lexical type declaration home could not be transported at every authenticated occurrence"
            );
        }
        self.queries.finish()?;
        self.moved.sort_by_key(|statement| statement.span().start);
        Ok((
            self.moved,
            ReboundHomes {
                references: self.rebound,
                fixed_references: self.fixed_references,
                stable_pairs: self.stable_pairs,
            },
            self.qualified.into_iter().map(|(_, home)| home).collect(),
        ))
    }
}
