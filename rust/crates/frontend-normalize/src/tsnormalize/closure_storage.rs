//! Replace an authored callable local annotation only after the source proves
//! its entire closed closure-object storage component, and the current tree
//! retains every declaration, use, assignment and creation of that component.
//! The generated class names, not an invented function/view type, are printed.
use super::lexical_identity::{LexicalDeclaration, resolved_direct_call, resolved_symbol};
use super::*;
use crate::check::{
    SourceSpan,
    type_projection::{
        ClosedMethodResult, ClosureArrayStorage, ClosureStorageBinding, ClosureStorageComponent,
    },
};
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_span::GetSpan;
use oxc_syntax::reference::ReferenceId;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_registration::{
    site::{InstanceSpan, Site},
    statement_order::execution_scope,
};
use typeudon_frontend_support::generics::CopyOrigins;

mod captures;
mod record_entries;
pub(super) use captures::GeneratedCaptures;
mod direct_entries;
pub(super) use direct_entries::DirectEntries;
mod ordered;
mod queries;
use super::closed_results as returns;
use super::retained_source::{authored_declaration, source_span};

#[derive(Clone)]
struct Target<'a> {
    symbol: Option<SymbolId>,
    proof: &'a ClosureStorageBinding,
}

struct Component<'a> {
    index: usize,
    proof: &'a ClosureStorageComponent,
    bindings: std::vec::Vec<Target<'a>>,
}

#[derive(Clone)]
struct Annotated {
    method: Option<ClosedMethodResult>,
    home: Option<SourceSpan>,
    declaration: SourceSpan,
    property: Option<SourceSpan>,
    omitted_properties: std::vec::Vec<SourceSpan>,
    annotation: Option<SourceSpan>,
    null: bool,
    undefined: bool,
    preserve_query: bool,
    class_property: bool,
    origins: std::vec::Vec<SourceSpan>,
}

#[derive(Default)]
pub(super) struct PreparedStorage {
    records: record_entries::Entries,
    pub components: std::vec::Vec<Prepared>,
    pub arrays: std::vec::Vec<crate::check::type_projection::ClosureArrayStorage>,
}

pub(super) struct Prepared {
    index: usize,
    signature: usize,
    bindings: std::vec::Vec<Annotated>,
    origins: std::vec::Vec<SourceSpan>,
    queries: std::vec::Vec<crate::check::type_projection::ClosureStorageQuery>,
    ordered_statements: std::vec::Vec<SourceSpan>,
    captures: std::vec::Vec<captures::PreparedCapture>,
}

pub(super) struct CreatedClosure<'a> {
    pub site: SourceSpan,
    pub signature: usize,
    pub class: &'a str,
}

fn classes_for_origin<'a>(
    copy_origins: Option<&CopyOrigins>,
    classes: &HashMap<SourceSpan, Option<(usize, &'a str)>>,
    origin: SourceSpan,
) -> std::vec::Vec<(usize, &'a str)> {
    let mut entries = std::vec::Vec::new();
    if let Some(entry) = classes.get(&origin).copied().flatten() {
        entries.push(entry);
    }
    for (site, entry) in classes {
        let Some(entry) = *entry else {
            continue;
        };
        if authored_declaration(copy_origins, *site) == origin {
            entries.push(entry);
        }
    }
    entries
}

fn authored_and_relocated_sites(
    copy_origins: Option<&CopyOrigins>,
    site: SourceSpan,
) -> std::vec::Vec<SourceSpan> {
    let mut sites = std::vec![site];
    let Some(copy_origins) = copy_origins else {
        return sites;
    };
    let origin = typeudon_hir::Origin {
        start: site.start,
        end: site.end,
    };
    if let Some(original) = copy_origins.original(origin) {
        sites.push(SourceSpan {
            start: original.start,
            end: original.end,
        });
    }
    sites
}

fn verified_arrays<'a>(
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    arrays: &[ClosureArrayStorage],
    prepared: &[Prepared],
    classes: Option<&HashMap<SourceSpan, Option<(usize, &str)>>>,
) -> HashSet<SourceSpan> {
    let linked = prepared.iter().flat_map(|item| {
        let proof = &checked.function_tags.closure_storage_components[item.index];
        proof
            .arrays
            .iter()
            .map(|array| (&array.storage, proof.bindings.as_slice()))
    });
    super::callable_arrays::verified(
        program,
        scoping,
        arrays
            .iter()
            .map(|array| (&array.storage, &[][..]))
            .chain(linked),
        classes,
    )
}

fn retains_arrays(component: &ClosureStorageComponent, verified: &HashSet<SourceSpan>) -> bool {
    component
        .arrays
        .iter()
        .all(|array| verified.contains(&array.storage.bindings[0].declaration))
}

pub(super) fn prepare_storage<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &mut CheckedSource,
    copy_origins: Option<&CopyOrigins>,
) -> PreparedStorage {
    let arrays = &checked.function_tags.closure_array_storage;
    let (mut components, records) = prepare(allocator, program, scoping, checked, copy_origins);
    let verified = verified_arrays(program, scoping, checked, arrays, &components, None);
    components.retain(|item| {
        retains_arrays(
            &checked.function_tags.closure_storage_components[item.index],
            &verified,
        )
    });
    // Only a retained declaration with every actual caller and argument
    // still in place authorizes the wider entry on the printed call.
    for item in &components {
        let proof = &checked.function_tags.closure_storage_components[item.index];
        checked
            .function_tags
            .result_forwards
            .extend(&proof.forwards);
    }
    PreparedStorage {
        records,
        components,
        arrays: arrays
            .iter()
            .filter(|array| verified.contains(&array.storage.bindings[0].declaration))
            .cloned()
            .collect(),
    }
}

fn prepare<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    copy_origins: Option<&CopyOrigins>,
) -> (std::vec::Vec<Prepared>, record_entries::Entries) {
    let facts = &checked.function_tags.closure_storage_components;
    if facts.is_empty() && checked.locals.record_entries.is_empty() {
        return Default::default();
    }
    let wanted: HashSet<_> = facts
        .iter()
        .flat_map(|c| {
            c.bindings.iter().map(|b| b.declaration).chain(
                c.queries
                    .iter()
                    .flat_map(|q| q.aliases.iter().map(|a| a.declaration)),
            )
        })
        .collect();
    let symbols = symbols_at(scoping, &wanted, copy_origins);
    let components: std::vec::Vec<_> = facts
        .iter()
        .enumerate()
        .filter_map(|(index, proof)| {
            if proof.bindings.len() > 64
                || proof.expressions.len() > 512
                || proof.origins.len() > 64
                || proof
                    .bindings
                    .iter()
                    .map(|binding| binding.uses.len())
                    .sum::<usize>()
                    > 512
            {
                return None;
            }
            let bindings = proof
                .bindings
                .iter()
                .map(|binding| Target {
                    symbol: symbols.get(&binding.declaration).copied().flatten(),
                    proof: binding,
                })
                .collect();
            Some(Component {
                index,
                proof,
                bindings,
            })
        })
        .collect();
    let mut inventory = Inventory::new(
        allocator,
        program,
        scoping,
        checked,
        &components,
        &symbols,
        copy_origins,
    );
    for entry in checked.locals.record_entries.values() {
        for input in &entry.arguments {
            inventory.calls.entry(input.call).or_default();
        }
    }
    inventory.visit_program(program);
    let entries = record_entries::prepare(program, &inventory);
    let result: std::vec::Vec<Prepared> = components
        .iter()
        .filter_map(|component| {
            if !inventory.authenticates(component) {
                return None;
            }
            let bindings = annotations(component, &inventory.class_property_declarations)?;
            Some(Prepared {
                index: component.index,
                signature: component.proof.signature,
                bindings,
                origins: component.proof.origins.clone(),
                queries: component.proof.queries.clone(),
                ordered_statements: component
                    .proof
                    .ordered
                    .as_ref()
                    .map_or_else(std::vec::Vec::new, |ordered| ordered.statements.clone()),
                captures: captures::prepare(component.proof),
            })
        })
        .collect();
    (result, entries)
}

fn annotations(
    component: &Component<'_>,
    class_properties: &HashSet<SourceSpan>,
) -> Option<std::vec::Vec<Annotated>> {
    let mut result = std::vec::Vec::new();
    for target in &component.bindings {
        let annotation = target.proof.annotation;
        let ordered_binding = component.proof.ordered.as_ref().and_then(|ordered| {
            ordered
                .binding_origins
                .iter()
                .find(|binding| binding.declaration == target.proof.declaration)
        });
        let class_property = class_properties.contains(&target.proof.declaration);
        // The complete inferred class-storage receipt lists every directly
        // stored origin. Like the ordered local receipt, it can materialize
        // the generated classes without inventing an authored annotation.
        let materialize = ordered_binding.is_some_and(|binding| binding.materialize)
            || class_property && target.proof.inferred_holder && target.proof.origins.len() > 1;
        if annotation.is_none() && !materialize {
            continue;
        }
        let origins = ordered_binding
            .map(|binding| binding.origins.clone())
            .unwrap_or_else(|| {
                if target.proof.origins.is_empty() {
                    component.proof.origins.clone()
                } else {
                    target.proof.origins.clone()
                }
            });
        if materialize && (annotation.is_some() || origins.len() < 2)
            || origins.is_empty()
            || !origins
                .iter()
                .all(|origin| component.proof.origins.contains(origin))
        {
            continue;
        }
        let mut preserve_query = false;
        if let Some(annotation) = annotation {
            for query in &component.proof.queries {
                if !query.annotations.contains(&annotation) {
                    continue;
                }
                if let Some(ordered) = &component.proof.ordered {
                    let Some((_, origin)) = ordered
                        .query_origins
                        .iter()
                        .find(|(site, _)| *site == query.query)
                    else {
                        continue;
                    };
                    if &origins != origin {
                        preserve_query = false;
                        break;
                    }
                }
                preserve_query = true;
            }
        }
        result.push(Annotated {
            method: target.proof.method.clone(),
            home: target.proof.home,
            declaration: target.proof.declaration,
            annotation,
            property: target.proof.property,
            omitted_properties: target.proof.omitted_properties.clone(),
            null: target.proof.null,
            undefined: target.proof.undefined,
            preserve_query,
            class_property,
            origins,
        });
    }
    Some(result)
}

fn symbols_at(
    scoping: &Scoping,
    wanted: &HashSet<SourceSpan>,
    copy_origins: Option<&CopyOrigins>,
) -> HashMap<SourceSpan, Option<SymbolId>> {
    let mut symbols = HashMap::default();
    for symbol in scoping.symbol_ids() {
        let site = source_span(scoping.symbol_span(symbol));
        let authored = authored_declaration(copy_origins, site);
        for key in [site, authored] {
            if wanted.contains(&key) {
                symbols.entry(key).or_insert(Some(symbol));
            }
        }
    }
    symbols
}

#[derive(Default)]
struct Observed {
    declaration: bool,
    invalid: bool,
    uses: HashSet<SourceSpan>,
    references: HashSet<ReferenceId>,
}

#[derive(Default)]
struct ExactSites {
    expected: HashSet<SourceSpan>,
    seen: HashSet<SourceSpan>,
    exact: HashSet<SourceSpan>,
    repeated: HashSet<SourceSpan>,
}

impl ExactSites {
    fn record(&mut self, site: SourceSpan, valid: bool) {
        if !self.seen.insert(site) {
            self.repeated.insert(site);
        }
        if valid {
            self.exact.insert(site);
        }
    }
    fn record_occurrence(&mut self, site: SourceSpan, authored: SourceSpan, valid: bool) {
        if self.expected.contains(&site) {
            self.record(site, valid);
        }
        if authored != site && self.expected.contains(&authored) {
            self.record(authored, valid);
        }
    }

    fn retains(&self, site: SourceSpan) -> bool {
        self.exact.contains(&site) && !self.repeated.contains(&site)
    }
}

struct CurrentCall {
    callee: SymbolId,
    arguments: std::vec::Vec<SourceSpan>,
}

fn use_site_matches(
    copy_origins: Option<&CopyOrigins>,
    expected: SourceSpan,
    site: SourceSpan,
) -> bool {
    expected == site || expected == authored_declaration(copy_origins, site)
}

struct Inventory<'s, 'a> {
    allocator: &'a Allocator,
    source: &'a str,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    copy_origins: Option<&'s CopyOrigins>,
    canonical_symbols: HashMap<SourceSpan, SymbolId>,
    targets: HashMap<SymbolId, Option<&'s ClosureStorageBinding>>,
    declarations: HashMap<SourceSpan, &'s ClosureStorageBinding>,
    observed: HashMap<SymbolId, Observed>,
    property_observed: HashMap<SourceSpan, Observed>,
    class_property_declarations: HashSet<SourceSpan>,
    calls: HashMap<SourceSpan, Option<CurrentCall>>,
    method_calls: HashMap<SourceSpan, Option<(u32, bool)>>,
    formals: HashMap<SymbolId, (SymbolId, usize, usize)>,
    assignments: HashMap<SourceSpan, SourceSpan>,
    expressions: ExactSites,
    statements: ExactSites,
    undefined: ExactSites,
    scopes: std::vec::Vec<Option<ScopeId>>,
    class_homes: std::vec::Vec<Option<SourceSpan>>,
    queries: queries::Retained<'s, 'a>,
    order: ordered::Inventory<'a>,
}

impl<'s, 'a> Inventory<'s, 'a> {
    fn new(
        allocator: &'a Allocator,
        program: &Program<'a>,
        scoping: &'s Scoping,
        checked: &'s CheckedSource,
        components: &[Component<'s>],
        symbols: &HashMap<SourceSpan, Option<SymbolId>>,
        copy_origins: Option<&'s CopyOrigins>,
    ) -> Self {
        let mut this = Self {
            allocator,
            source: program.source_text,
            scoping,
            checked,
            copy_origins,
            canonical_symbols: symbols
                .iter()
                .filter_map(|(declaration, symbol)| symbol.map(|symbol| (*declaration, symbol)))
                .collect(),
            targets: HashMap::default(),
            declarations: HashMap::default(),
            observed: HashMap::default(),
            property_observed: HashMap::default(),
            class_property_declarations: HashSet::default(),
            calls: HashMap::default(),
            method_calls: HashMap::default(),
            formals: HashMap::default(),
            assignments: HashMap::default(),
            expressions: Default::default(),
            statements: Default::default(),
            undefined: Default::default(),
            scopes: std::vec::Vec::new(),
            class_homes: std::vec::Vec::new(),
            order: ordered::Inventory::new(
                allocator,
                program.source_text,
                true,
                components.iter().flat_map(|component| {
                    component
                        .proof
                        .ordered
                        .iter()
                        .flat_map(|ordered| &ordered.statements)
                }),
            ),
            queries: queries::Retained::new(
                allocator,
                program.source_text,
                scoping,
                checked,
                components
                    .iter()
                    .flat_map(|component| &component.proof.queries),
                symbols,
            ),
        };
        for component in components {
            for binding in &component.bindings {
                if let Some(symbol) = binding.symbol {
                    this.targets.entry(symbol).or_insert(Some(binding.proof));
                }
                this.declarations
                    .insert(binding.proof.declaration, binding.proof);
                if let Some(method) = &binding.proof.method {
                    for &call in &method.calls {
                        this.method_calls
                            .entry(call)
                            .and_modify(|entry| *entry = None)
                            .or_insert(Some((
                                binding.proof.declaration.start,
                                method.static_method,
                            )));
                    }
                }
            }
            this.expressions
                .expected
                .extend(component.proof.expressions.iter().copied());
            this.assignments
                .extend(component.proof.assignments.iter().copied());
            this.statements
                .expected
                .extend(component.proof.assignments.iter().map(|(stmt, _)| *stmt));
            this.undefined
                .expected
                .extend(component.proof.undefined_reads.iter().copied());
        }
        for symbol in scoping.symbol_ids() {
            let site = source_span(scoping.symbol_span(symbol));
            let authored = authored_declaration(copy_origins, site);
            let Some(proof) = this.declarations.get(&authored).copied() else {
                continue;
            };
            this.targets.entry(symbol).or_insert(Some(proof));
        }
        // A lift prepends captures. Pair the retained formal and argument
        // by their actual current position, never by the source index alone.
        for function in program.body.iter().filter_map(top_level::declared_function) {
            let Some(owner) = LexicalDeclaration::of_function(function, scoping) else {
                continue;
            };
            let Some(scope) = function.scope_id.get() else {
                continue;
            };
            let params = &function.params.items;
            for (position, param) in params.iter().enumerate() {
                let Some(formal) = LexicalDeclaration::of_parameter(param, scope, scoping) else {
                    continue;
                };
                let Some(Some(proof)) = this.targets.get(&formal.symbol) else {
                    continue;
                };
                if proof.arguments.is_empty() || param.initializer.is_some() || param.optional {
                    continue;
                }
                let Some(annotation) = param.type_annotation.as_ref() else {
                    continue;
                };
                let span = source_span(annotation.type_annotation.span());
                if proof.annotation != Some(span)
                    || !super::retained_source::annotation_matches(
                        allocator,
                        this.source,
                        span,
                        &annotation.type_annotation,
                    )
                {
                    continue;
                }
                this.formals
                    .insert(formal.symbol, (owner.symbol, position, params.len()));
                this.observed.entry(formal.symbol).or_default().declaration = true;
                for &(call, _) in &proof.arguments {
                    this.calls.insert(call, None);
                }
            }
        }
        this
    }

    fn scope(&self) -> Option<ScopeId> {
        self.scopes.last().copied().flatten()
    }

    fn observation_symbol(&self, symbol: SymbolId, proof: &ClosureStorageBinding) -> SymbolId {
        if self.targets.contains_key(&symbol) {
            symbol
        } else {
            self.canonical_symbols
                .get(&proof.declaration)
                .copied()
                .unwrap_or(symbol)
        }
    }

    fn symbol_names_binding(&self, symbol: SymbolId, proof: &ClosureStorageBinding) -> bool {
        let declaration = source_span(self.scoping.symbol_span(symbol));
        authored_declaration(self.copy_origins, declaration) == proof.declaration
    }

    fn record_proof_site(
        &mut self,
        symbol: SymbolId,
        _proof: &ClosureStorageBinding,
        site: SourceSpan,
        reference: Option<ReferenceId>,
        valid: bool,
    ) {
        let seen = self.observed.entry(symbol).or_default();
        if !valid {
            seen.invalid = true;
            return;
        }
        seen.uses.insert(site);
        seen.uses
            .insert(authored_declaration(self.copy_origins, site));
        if let Some(reference) = reference {
            seen.references.insert(reference);
        }
    }

    fn record_proof_site_for_property(
        &mut self,
        declaration: SourceSpan,
        site: SourceSpan,
        reference: Option<ReferenceId>,
        valid: bool,
    ) {
        let seen = self.property_observed.entry(declaration).or_default();
        if !valid {
            seen.invalid = true;
            return;
        }
        seen.uses.insert(site);
        seen.uses
            .insert(authored_declaration(self.copy_origins, site));
        if let Some(reference) = reference {
            seen.references.insert(reference);
        }
    }

    fn record_site_use(&mut self, site: SourceSpan, reference: Option<ReferenceId>, valid: bool) {
        let hits: std::vec::Vec<_> = self
            .targets
            .iter()
            .filter_map(|(&symbol, slot)| {
                let proof = (*slot).as_ref()?;
                proof
                    .uses
                    .iter()
                    .any(|use_| use_site_matches(self.copy_origins, use_.span, site))
                    .then_some(symbol)
            })
            .collect();
        for symbol in hits {
            let Some(proof) = self.targets.get(&symbol).copied().flatten() else {
                continue;
            };
            self.record_proof_site(symbol, proof, site, reference, valid);
        }
        let property_hits: std::vec::Vec<_> = self
            .declarations
            .iter()
            .filter_map(|(&declaration, proof)| {
                ((self.class_property_declarations.contains(&declaration)
                    || proof.method.is_some())
                    && proof.uses.iter().any(|use_| use_.span == site))
                .then_some(declaration)
            })
            .collect();
        for declaration in property_hits {
            self.record_proof_site_for_property(declaration, site, reference, valid);
        }
    }

    fn binding_seen<'b>(
        &'b self,
        target: &Target<'b>,
        proof: &ClosureStorageBinding,
    ) -> Option<&'b Observed> {
        if proof.method.is_some()
            || self
                .class_property_declarations
                .contains(&proof.declaration)
        {
            return self.property_observed.get(&proof.declaration);
        }
        let symbol = target
            .symbol
            .or_else(|| self.canonical_symbols.get(&proof.declaration).copied());
        symbol.and_then(|symbol| self.observed.get(&symbol))
    }

    fn authenticates(&self, component: &Component<'_>) -> bool {
        component
            .proof
            .ordered
            .as_ref()
            .is_none_or(|ordered| self.order.authenticates(&ordered.statements))
            && self.queries.authenticates(&component.proof.queries)
            && component.bindings.iter().all(|target| {
                let proof = target.proof;
                let Some(seen) = self.binding_seen(target, proof) else {
                    return false;
                };
                if !proof.arguments.is_empty() {
                    let Some(symbol) = target.symbol else {
                        return false;
                    };
                    let Some(&(owner, index, count)) = self.formals.get(&symbol) else {
                        return false;
                    };
                    if self.scoping.get_resolved_references(owner).count() != proof.arguments.len()
                        || !proof.arguments.iter().all(|&(site, argument)| {
                            let Some(Some(call)) = self.calls.get(&site) else {
                                return false;
                            };
                            call.callee == owner
                                && call.arguments.len() == count
                                && call.arguments.get(index) == Some(&argument)
                        })
                    {
                        return false;
                    }
                }
                seen.declaration
                    && !seen.invalid
                    && proof.uses.iter().all(|use_| seen.uses.contains(&use_.span))
            })
            && (component
                .bindings
                .iter()
                .all(|target| target.proof.annotation.is_some() && target.proof.method.is_none())
                || component
                    .proof
                    .expressions
                    .iter()
                    .all(|site| self.expressions.retains(*site)))
            && component
                .proof
                .assignments
                .iter()
                .all(|(stmt, _)| self.statements.retains(*stmt))
            && component
                .proof
                .undefined_reads
                .iter()
                .all(|site| self.undefined.retains(*site))
    }

    fn check_declaration(
        &self,
        declaration: &VariableDeclarator<'a>,
        kind: VariableDeclarationKind,
        proof: &ClosureStorageBinding,
        symbol: SymbolId,
        name: &BindingIdentifier<'a>,
    ) -> bool {
        let Some(scope) = self.scope() else {
            return false;
        };
        let expected_kind = if proof.constant {
            VariableDeclarationKind::Const
        } else {
            VariableDeclarationKind::Let
        };
        if !proof.arguments.is_empty()
            || kind != expected_kind
            || authored_declaration(self.copy_origins, source_span(name.span)) != proof.declaration
            || !LexicalDeclaration::of_variable(declaration, kind, scope, self.scoping)
                .is_some_and(|found| found.symbol == symbol)
            || declaration
                .init
                .as_ref()
                .map(|init| authored_declaration(self.copy_origins, source_span(init.span())))
                != proof.initializer
        {
            return false;
        }
        match (proof.annotation, declaration.type_annotation.as_ref()) {
            (None, None) => true,
            (Some(span), Some(annotation)) => {
                let tree_span = source_span(annotation.type_annotation.span());
                authored_declaration(self.copy_origins, tree_span) == span
                    && super::retained_source::annotation_matches(
                        self.allocator,
                        self.source,
                        tree_span,
                        &annotation.type_annotation,
                    )
            }
            _ => false,
        }
    }

    fn check_property(
        &self,
        property: &PropertyDefinition<'a>,
        proof: &ClosureStorageBinding,
        key_span: Span,
    ) -> bool {
        if !proof.arguments.is_empty()
            || authored_declaration(self.copy_origins, source_span(key_span)) != proof.declaration
        {
            return false;
        }
        if let Some(initializer) = proof.initializer {
            let Some(value) = property.value.as_ref() else {
                return false;
            };
            if !self.checked.project_calls.method_slots.contains(
                &typeudon_frontend_registration::site::InstancePosition::from_oxc(key_span.start),
            ) || authored_declaration(self.copy_origins, source_span(value.span()))
                != initializer
                || !super::method_fields::slot_initializer_matches(
                    self.allocator,
                    self.source,
                    proof.declaration,
                    initializer,
                    value,
                )
            {
                return false;
            }
        }
        match (proof.annotation, property.type_annotation.as_ref()) {
            (None, None) => true,
            (Some(span), Some(annotation)) => {
                let tree_span = source_span(annotation.type_annotation.span());
                authored_declaration(self.copy_origins, tree_span) == span
                    && super::retained_source::annotation_matches(
                        self.allocator,
                        self.source,
                        tree_span,
                        &annotation.type_annotation,
                    )
            }
            _ => false,
        }
    }

    fn check_function_return(
        &self,
        function: &Function<'a>,
        proof: &ClosureStorageBinding,
        symbol: SymbolId,
        id: &BindingIdentifier<'a>,
    ) -> bool {
        if !proof.arguments.is_empty()
            || authored_declaration(self.copy_origins, source_span(id.span)) != proof.declaration
            || id.symbol_id.get() != Some(symbol)
        {
            return false;
        }
        match (proof.annotation, function.return_type.as_ref()) {
            (None, None) => true,
            (Some(span), Some(annotation)) => {
                let tree_span = source_span(annotation.type_annotation.span());
                authored_declaration(self.copy_origins, tree_span) == span
                    && super::retained_source::annotation_matches(
                        self.allocator,
                        self.source,
                        tree_span,
                        &annotation.type_annotation,
                    )
            }
            _ => false,
        }
    }

    fn check_use(
        &self,
        id: &IdentifierReference<'a>,
        reference: ReferenceId,
        symbol: SymbolId,
        proof: &ClosureStorageBinding,
    ) -> bool {
        let Some(scope) = self.scope() else {
            return false;
        };
        let site = source_span(id.span);
        let Some(expected) = proof
            .uses
            .iter()
            .find(|use_| use_site_matches(self.copy_origins, use_.span, site))
        else {
            return false;
        };
        let class_field = proof.initializer.is_none()
            && proof.arguments.is_empty()
            && proof.home.is_some_and(|home| home != proof.declaration);
        let Some(resolved) = resolved_symbol(id, reference, scope, self.scoping) else {
            return false;
        };
        let Some(use_symbol) = resolved else {
            return false;
        };
        if class_field {
            return use_symbol == symbol || self.symbol_names_binding(use_symbol, proof);
        }
        if use_symbol != symbol && !self.symbol_names_binding(use_symbol, proof) {
            return false;
        }
        if execution_scope(self.scoping, scope)
            != execution_scope(self.scoping, self.scoping.symbol_scope_id(use_symbol))
            && !(proof.capture_reads.contains(&expected.span)
                && !expected.write
                && !expected.type_query)
        {
            return false;
        }
        let current = self.scoping.get_reference(reference);
        if expected.type_query {
            super::lexical_queries::type_read(current.flags())
        } else if expected.write {
            if class_field {
                current.is_write()
            } else {
                current.is_write() && !current.is_read()
            }
        } else {
            current.is_read() && !current.is_write()
        }
    }
}

impl<'a> Visit<'a> for Inventory<'_, 'a> {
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

    fn visit_class(&mut self, class: &Class<'a>) {
        self.class_homes
            .push(class.id.as_ref().map(|id| source_span(id.span)));
        walk::walk_class(self, class);
        self.class_homes.pop();
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        if let PropertyKey::StaticIdentifier(key) = &method.key {
            let site = source_span(key.span);
            if let Some(proof) = self.declarations.get(&site).copied()
                && let Some(result) = &proof.method
            {
                let valid = returns::matches(
                    returns::Source {
                        allocator: self.allocator,
                        text: self.source,
                        copies: self.copy_origins,
                    },
                    method,
                    returns::Site {
                        class: self.class_homes.last().copied().flatten(),
                        declaration: proof.declaration,
                        home: proof.home,
                        annotation: proof.annotation,
                        proof: result,
                    },
                );
                let seen = self.property_observed.entry(site).or_default();
                seen.invalid |= seen.declaration || !valid;
                seen.declaration = true;
            }
        }
        walk::walk_method_definition(self, method);
    }

    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        for declarator in &declaration.declarations {
            let BindingPattern::BindingIdentifier(name) = &declarator.id else {
                continue;
            };
            let site = source_span(name.span);
            let authored = authored_declaration(self.copy_origins, site);
            let Some(symbol) = name.symbol_id.get() else {
                continue;
            };
            let Some(proof) = self
                .targets
                .get(&symbol)
                .copied()
                .flatten()
                .or_else(|| self.declarations.get(&authored).copied())
            else {
                continue;
            };
            let valid = self.check_declaration(declarator, declaration.kind, proof, symbol, name);
            let record_symbol = self.observation_symbol(symbol, proof);
            let seen = self.observed.entry(record_symbol).or_default();
            if !valid {
                seen.invalid = true;
            } else {
                seen.declaration = true;
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }

    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        let PropertyKey::StaticIdentifier(key) = &property.key else {
            walk::walk_property_definition(self, property);
            return;
        };
        let site = source_span(key.span);
        let Some(proof) = self.declarations.get(&site).copied() else {
            walk::walk_property_definition(self, property);
            return;
        };
        if !proof.home.is_some_and(|home| home != proof.declaration)
            || !self.declarations.contains_key(&site)
        {
            walk::walk_property_definition(self, property);
            return;
        }
        let valid = self.check_property(property, proof, key.span);
        self.class_property_declarations.insert(site);
        let seen = self.property_observed.entry(site).or_default();
        seen.invalid |= seen.declaration || !valid;
        seen.declaration = true;
        walk::walk_property_definition(self, property);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        let function_site = source_span(function.span);
        let authored_site = authored_declaration(self.copy_origins, function_site);
        if function.r#type == FunctionType::FunctionDeclaration
            && self.expressions.expected.contains(&authored_site)
        {
            let valid = super::retained_source::function_declaration_matches(
                self.allocator,
                self.source,
                function_site,
                function,
            );
            self.expressions
                .record_occurrence(function_site, authored_site, valid);
        }
        let Some(id) = &function.id else {
            walk::walk_function(self, function, flags);
            return;
        };
        let site = source_span(id.span);
        let authored = authored_declaration(self.copy_origins, site);
        let Some(symbol) = id.symbol_id.get() else {
            walk::walk_function(self, function, flags);
            return;
        };
        let Some(proof) = self
            .targets
            .get(&symbol)
            .copied()
            .flatten()
            .or_else(|| self.declarations.get(&authored).copied())
        else {
            walk::walk_function(self, function, flags);
            return;
        };
        let valid = self.check_function_return(function, proof, symbol, id);
        let record_symbol = self.observation_symbol(symbol, proof);
        let seen = self.observed.entry(record_symbol).or_default();
        if !valid {
            seen.invalid = true;
        } else {
            seen.declaration = true;
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        let site = source_span(expression.span());
        let authored = authored_declaration(self.copy_origins, site);
        let valid = super::retained_source::expression_matches(
            self.allocator,
            self.source,
            site,
            expression,
        );
        // An unrelocated occurrence is one observation, not two copies of
        // its authored identity. Real duplicate occurrences remain repeated.
        self.expressions.record_occurrence(site, authored, valid);
        walk::walk_expression(self, expression);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let site = source_span(call.span);
        if self.calls.contains_key(&site) {
            let actual = (|| {
                let Expression::Identifier(callee) = &call.callee else {
                    return None;
                };
                let owner = resolved_direct_call(
                    call,
                    callee.reference_id.get()?,
                    self.scope()?,
                    self.scoping,
                )?;
                Some(CurrentCall {
                    callee: owner.symbol,
                    arguments: call
                        .arguments
                        .iter()
                        .map(|arg| source_span(arg.span()))
                        .collect(),
                })
            })();
            if let Some(slot) = self.calls.get_mut(&site) {
                if slot.is_some() || actual.is_none() {
                    self.calls.remove(&site);
                } else {
                    *slot = actual;
                }
            }
        }
        let valid = self.method_calls.get(&site).is_none_or(|target| {
            target.is_some_and(|(target, static_method)| {
                returns::matches_call_target(self.checked, call, target, static_method)
            })
        });
        self.record_site_use(site, None, valid);
        walk::walk_call_expression(self, call);
    }

    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        let site = source_span(statement.span);
        self.record_site_use(site, None, true);
        walk::walk_return_statement(self, statement);
    }

    fn visit_assignment_expression(&mut self, expression: &AssignmentExpression<'a>) {
        let site = source_span(expression.span);
        if let AssignmentTarget::StaticMemberExpression(member) = &expression.left {
            let key_site = source_span(member.property.span);
            self.record_site_use(key_site, None, true);
        }
        self.record_site_use(site, None, true);
        walk::walk_assignment_expression(self, expression);
    }

    fn visit_binary_expression(&mut self, expression: &BinaryExpression<'a>) {
        let site = source_span(expression.span);
        self.record_site_use(site, None, true);
        walk::walk_binary_expression(self, expression);
    }

    fn visit_expression_statement(&mut self, statement: &ExpressionStatement<'a>) {
        let site = source_span(statement.span);
        self.record_site_use(site, None, true);
        self.record_site_use(source_span(statement.expression.span()), None, true);
        if let Some(&expected) = self.assignments.get(&site) {
            let valid = source_span(statement.expression.span()) == expected
                && super::retained_source::expression_matches(
                    self.allocator,
                    self.source,
                    expected,
                    &statement.expression,
                );
            self.statements.record(site, valid);
        }
        walk::walk_expression_statement(self, statement);
    }

    fn visit_ts_type_alias_declaration(&mut self, declaration: &TSTypeAliasDeclaration<'a>) {
        self.queries.declaration(declaration, self.scope());
        walk::walk_ts_type_alias_declaration(self, declaration);
    }

    fn visit_ts_type(&mut self, ty: &TSType<'a>) {
        self.queries.type_reference(ty);
        walk::walk_ts_type(self, ty);
    }
    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        self.queries.query(query, self.scope());
        walk::walk_ts_type_query(self, query);
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        let site = source_span(id.span);
        let reference = id
            .reference_id
            .get()
            .filter(|r| r.index() < self.scoping.references_len());
        if self.undefined.expected.contains(&site) {
            let valid = reference.zip(self.scope()).is_some_and(|(r, scope)| {
                resolved_symbol(id, r, scope, self.scoping) == Some(None)
                    && self.scoping.get_reference(r).is_read()
                    && !self.scoping.get_reference(r).is_write()
                    && self
                        .checked
                        .references
                        .undefined_references
                        .contains(&Site::of_oxc_ident(id))
            });
            self.undefined.record(site, valid);
        }
        let Some(reference) = reference else { return };
        self.queries.reference(id, reference, self.scope());
        let Some(symbol) = self.scoping.get_reference(reference).symbol_id() else {
            return;
        };
        if let Some(Some(proof)) = self.targets.get(&symbol).copied() {
            if !proof
                .uses
                .iter()
                .any(|use_| use_site_matches(self.copy_origins, use_.span, site))
            {
                return;
            }
            let record_symbol = self.observation_symbol(symbol, proof);
            let valid = self.check_use(id, reference, record_symbol, proof);
            if self
                .class_property_declarations
                .contains(&proof.declaration)
            {
                self.record_proof_site_for_property(
                    proof.declaration,
                    site,
                    Some(reference),
                    valid,
                );
            } else {
                self.record_proof_site(record_symbol, proof, site, Some(reference), valid);
            }
            return;
        }
        let authored = authored_declaration(self.copy_origins, site);
        if let Some(proof) = self.declarations.get(&authored).copied()
            && proof
                .uses
                .iter()
                .any(|use_| use_site_matches(self.copy_origins, use_.span, site))
        {
            let record_symbol = self.observation_symbol(symbol, proof);
            let valid = self.check_use(id, reference, record_symbol, proof);
            if self
                .class_property_declarations
                .contains(&proof.declaration)
            {
                self.record_proof_site_for_property(
                    proof.declaration,
                    site,
                    Some(reference),
                    valid,
                );
            } else {
                self.record_proof_site(record_symbol, proof, site, Some(reference), valid);
            }
            return;
        }
        let valid = self
            .scope()
            .is_some_and(|scope| resolved_symbol(id, reference, scope, self.scoping).is_some());
        self.record_site_use(site, Some(reference), valid);
    }
}

#[derive(Clone)]
struct PrintBinding {
    binding: Annotated,
    classes: std::vec::Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct BindingSite {
    declaration: SourceSpan,
    home: Option<SourceSpan>,
}

pub(super) fn apply<'a, 'c>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    storage: &PreparedStorage,
    created: impl Iterator<Item = CreatedClosure<'c>>,
    bindings: &mut Bindings,
) -> anyhow::Result<GeneratedCaptures> {
    let copy_origins = bindings.closure_storage_copy_origins.as_ref();
    let prepared = &storage.components;
    if prepared.is_empty()
        && storage.arrays.is_empty()
        && storage.records.is_empty()
        && checked.function_tags.result_overloads.is_empty()
    {
        return Ok(GeneratedCaptures::default());
    }
    let retained_queries = queries::after(allocator, program, scoping, checked, prepared);
    let mut classes = HashMap::default();
    for closure in created {
        for site in authored_and_relocated_sites(copy_origins, closure.site) {
            classes
                .entry(site)
                .or_insert(Some((closure.signature, closure.class)));
        }
    }
    record_entries::apply(
        allocator,
        program,
        checked,
        &storage.records,
        &classes,
        &mut bindings.output_record_accessors,
    );
    let verified = verified_arrays(
        program,
        scoping,
        checked,
        &storage.arrays,
        prepared,
        Some(&classes),
    );
    let linked = prepared
        .iter()
        .map(|item| &checked.function_tags.closure_storage_components[item.index])
        .filter(|component| retains_arrays(component, &verified))
        .flat_map(|component| &component.arrays);
    apply_arrays(
        allocator,
        program,
        checked,
        storage.arrays.iter().chain(linked),
        &verified,
        copy_origins,
        &classes,
    );
    let mut generated = GeneratedCaptures::default();
    let track = !checked.function_tags.result_overloads.is_empty()
        || !checked
            .function_tags
            .required_callable_capture_reads
            .is_empty()
        || checked.function_tags.trailing_receivers.keys().any(|call| {
            InstanceSpan::from_oxc(Span::new(call.start, call.end))
                .is_some_and(|site| checked.function_tags.closure_calls.contains_key(&site))
        });
    let mut expected: HashMap<SourceSpan, HashSet<BindingSite>> = HashMap::default();
    let mut validated = HashSet::default();
    let mut targets: std::vec::Vec<PrintBinding> = std::vec::Vec::new();
    for component in prepared {
        if !retains_arrays(
            &checked.function_tags.closure_storage_components[component.index],
            &verified,
        ) {
            continue;
        }
        if retained_queries
            .as_ref()
            .is_some_and(|queries| !queries.authenticates(component))
        {
            continue;
        }
        generated.add(component, checked, copy_origins, &classes);
        if track
            && actual_classes(
                copy_origins,
                &classes,
                &checked.function_tags,
                component.signature,
                &component.origins,
            )
            .is_some()
        {
            for &origin in &component.origins {
                validated.insert(origin);
                expected.entry(origin).or_default();
            }
        }
        for binding in &component.bindings {
            if track && !binding.preserve_query {
                for &origin in &binding.origins {
                    expected
                        .entry(origin)
                        .or_default()
                        .insert(binding_site(binding));
                }
            }
            let Some(classes) = actual_classes(
                copy_origins,
                &classes,
                &checked.function_tags,
                component.signature,
                &binding.origins,
            ) else {
                continue;
            };
            targets.push(PrintBinding {
                binding: binding.clone(),
                classes,
            });
        }
    }
    targets.retain(|target| !target.binding.preserve_query);
    let mut check = Annotations {
        allocator,
        source: program.source_text,
        targets: &targets,
        method_targets: method_targets(&targets),
        matched: HashMap::default(),
        class_homes: std::vec::Vec::new(),
        copy_origins,
    };
    check.visit_program(program);
    let valid: HashSet<usize> = check
        .matched
        .into_iter()
        .filter_map(|(index, count)| (count > 0).then_some(index))
        .collect();
    let bindings: HashMap<BindingSite, PrintBinding> = targets
        .into_iter()
        .enumerate()
        .filter_map(|(index, target)| {
            if !valid.contains(&index) {
                return None;
            }
            Some((binding_site(&target.binding), target))
        })
        .collect();
    let mut pass = Print {
        allocator,
        source: program.source_text,
        bindings,
        class_homes: std::vec::Vec::new(),
        copy_origins: copy_origins.cloned(),
        projected_bindings: std::cell::RefCell::new(HashSet::default()),
        track,
    };
    pass.visit_program(program);
    let projected = pass.projected_bindings.into_inner();
    generated.projected_origins = expected
        .into_iter()
        .filter_map(|(origin, bindings)| {
            (validated.contains(&origin) && bindings.is_subset(&projected)).then_some(origin)
        })
        .collect();
    if checked.function_tags.result_overloads.values().any(|body| {
        !projected
            .iter()
            .any(|site| site.declaration.start == body.0)
    }) {
        typeudon_hir::bail_unsupported!(
            "the overloaded function result has no retained closure storage"
        );
    }
    Ok(generated)
}

/// The generated class spelling comes from the same actual closure origin
/// resolver as scalar closure storage.
fn apply_arrays<'a, 'b>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    arrays: impl Iterator<Item = &'b ClosureArrayStorage>,
    verified: &HashSet<SourceSpan>,
    copy_origins: Option<&CopyOrigins>,
    classes: &HashMap<SourceSpan, Option<(usize, &str)>>,
) {
    struct Target {
        annotation: crate::check::type_projection::CallableElementAnnotation,
        readonly: Option<bool>,
        names: std::vec::Vec<String>,
    }
    let mut targets = HashMap::default();
    for array in arrays {
        if !verified.contains(&array.storage.bindings[0].declaration) {
            continue;
        }
        let Some(names) = actual_classes(
            copy_origins,
            classes,
            &checked.function_tags,
            array.signature,
            &array.storage.origins,
        ) else {
            continue;
        };
        for binding in &array.storage.bindings {
            if let Some(annotation) = binding.annotation {
                targets.insert(
                    binding.declaration,
                    Target {
                        annotation: crate::check::type_projection::CallableElementAnnotation {
                            annotation,
                            null: false,
                            undefined: false,
                        },
                        readonly: Some(binding.readonly),
                        names: names.clone(),
                    },
                );
            }
        }
        for binding in &array.storage.element_bindings {
            targets.insert(
                binding.declaration,
                Target {
                    annotation: binding.annotation,
                    readonly: None,
                    names: names.clone(),
                },
            );
        }
    }
    struct PrintArrays<'a> {
        builder: oxc_ast::builder::AstBuilder<'a>,
        targets: HashMap<SourceSpan, Target>,
    }
    impl<'a> VisitMut<'a> for PrintArrays<'a> {
        fn visit_variable_declarator(&mut self, node: &mut VariableDeclarator<'a>) {
            if let BindingPattern::BindingIdentifier(id) = &node.id
                && let Some(target) = self.targets.get(&source_span(id.span))
                && node.type_annotation.as_ref().is_some_and(|ann| {
                    source_span(ann.type_annotation.span()) == target.annotation.annotation
                })
            {
                let element = class_type(
                    &target.names,
                    target.annotation.null,
                    target.annotation.undefined,
                    &self.builder,
                );
                let ty = match target.readonly {
                    Some(readonly) => {
                        super::synthesized_functions::array_type(element, readonly, &self.builder)
                    }
                    None => element,
                };
                node.type_annotation = Some(TSTypeAnnotation::boxed(SPAN, ty, &self.builder));
            }
            walk_mut::walk_variable_declarator(self, node);
        }
    }
    PrintArrays {
        builder: oxc_ast::builder::AstBuilder::new(allocator),
        targets,
    }
    .visit_program(program);
}

fn actual_classes(
    copy_origins: Option<&CopyOrigins>,
    classes: &HashMap<SourceSpan, Option<(usize, &str)>>,
    tags: &crate::check::FunctionTagFacts,
    signature: usize,
    origins: &[SourceSpan],
) -> Option<std::vec::Vec<String>> {
    let mut names = std::vec::Vec::new();
    for &origin in origins {
        let entries = classes_for_origin(copy_origins, classes, origin);
        if entries.is_empty() {
            return None;
        }
        for (actual, name) in entries {
            if actual != signature && !tags.supers_of(actual).contains(&signature) {
                return None;
            }
            names.push(name.to_owned());
        }
    }
    names.sort();
    names.dedup();
    (!names.is_empty()).then_some(names)
}

fn new_closure_class<'a>(expression: &Expression<'a>) -> Option<&'a str> {
    let Expression::NewExpression(new) = expression else {
        return None;
    };
    let Expression::Identifier(id) = &new.callee else {
        return None;
    };
    Some(id.name.as_str())
}

fn retained_annotation_matches<'a>(
    allocator: &Allocator,
    source: &str,
    binding: &Annotated,
    annotation: Option<&TSTypeAnnotation<'a>>,
    copy_origins: Option<&CopyOrigins>,
) -> bool {
    annotation.map_or(
        binding.annotation.is_none() && binding.property.is_none(),
        |annotation| {
            let Some(span) = binding.annotation else {
                return false;
            };
            let ty = &annotation.type_annotation;
            let tree_span = source_span(ty.span());
            if authored_declaration(copy_origins, tree_span) != span
                || !super::retained_source::annotation_matches(allocator, source, tree_span, ty)
            {
                return false;
            }
            let Some(slot) = binding.property else {
                return true;
            };
            let TSType::TSTypeLiteral(record) = ty else {
                return false;
            };
            record_annotation_matches(record, slot, &binding.omitted_properties)
        },
    )
}

fn record_annotation_matches(
    record: &TSTypeLiteral<'_>,
    selected: SourceSpan,
    omitted: &[SourceSpan],
) -> bool {
    if record.members.len() != 1 + omitted.len() {
        return false;
    }
    let mut seen = HashSet::default();
    record.members.iter().all(|member| {
        let TSSignature::TSPropertySignature(field) = member else {
            return false;
        };
        let Some(annotation) = &field.type_annotation else {
            return false;
        };
        let span = source_span(annotation.type_annotation.span());
        seen.insert(span) && (span == selected || field.optional && omitted.contains(&span))
    })
}

fn class_field_binding(binding: &Annotated) -> bool {
    binding.class_property
}

fn binding_site(binding: &Annotated) -> BindingSite {
    BindingSite {
        declaration: binding.declaration,
        home: if class_field_binding(binding) {
            None
        } else {
            binding.home
        },
    }
}

fn method_targets(targets: &[PrintBinding]) -> HashMap<SourceSpan, std::vec::Vec<usize>> {
    let mut methods: HashMap<_, std::vec::Vec<_>> = HashMap::default();
    for (index, target) in targets.iter().enumerate() {
        if target.binding.method.is_some() {
            methods
                .entry(target.binding.declaration)
                .or_default()
                .push(index);
        }
    }
    methods
}

struct Annotations<'s, 'a> {
    allocator: &'a Allocator,
    source: &'a str,
    targets: &'s [PrintBinding],
    method_targets: HashMap<SourceSpan, std::vec::Vec<usize>>,
    matched: HashMap<usize, usize>,
    class_homes: std::vec::Vec<Option<SourceSpan>>,
    copy_origins: Option<&'s CopyOrigins>,
}
impl<'a> Annotations<'_, 'a> {
    fn matching_target_indices(
        &self,
        declaration: SourceSpan,
        annotation: Option<&TSTypeAnnotation<'a>>,
        initializer: Option<&Expression<'a>>,
        home: Option<SourceSpan>,
    ) -> std::vec::Vec<usize> {
        let declaration = authored_declaration(self.copy_origins, declaration);
        let mut matches: std::vec::Vec<usize> = self
            .targets
            .iter()
            .enumerate()
            .filter_map(|(index, target)| {
                if target.binding.declaration != declaration
                    || !retained_annotation_matches(
                        self.allocator,
                        self.source,
                        &target.binding,
                        annotation,
                        self.copy_origins,
                    )
                {
                    return None;
                }
                if !class_field_binding(&target.binding)
                    && let (Some(expected), Some(actual)) = (target.binding.home, home)
                    && expected != actual
                {
                    return None;
                }
                if let Some(initializer) = initializer
                    && let Some(class_name) = new_closure_class(initializer)
                    && !target.classes.iter().any(|class| class == class_name)
                {
                    return None;
                }
                Some(index)
            })
            .collect();
        if matches.len() != 1 && home.is_some() {
            matches = self
                .targets
                .iter()
                .enumerate()
                .filter_map(|(index, target)| {
                    (target.binding.declaration == declaration
                        && retained_annotation_matches(
                            self.allocator,
                            self.source,
                            &target.binding,
                            annotation,
                            self.copy_origins,
                        ))
                    .then_some(index)
                })
                .collect();
        }
        matches
    }

    fn observe(
        &mut self,
        pattern: &BindingPattern<'a>,
        annotation: Option<&TSTypeAnnotation<'a>>,
        initializer: Option<&Expression<'a>>,
        home: Option<SourceSpan>,
    ) {
        if let BindingPattern::BindingIdentifier(name) = pattern {
            let declaration = source_span(name.span);
            for index in self.matching_target_indices(declaration, annotation, initializer, home) {
                *self.matched.entry(index).or_default() += 1;
            }
        }
    }

    fn observe_function(
        &mut self,
        function: &Function<'a>,
        annotation: Option<&TSTypeAnnotation<'a>>,
    ) {
        let Some(id) = &function.id else {
            return;
        };
        let declaration = source_span(id.span);
        let home = Some(source_span(function.span));
        for index in self.matching_target_indices(declaration, annotation, None, home) {
            *self.matched.entry(index).or_default() += 1;
        }
    }

    fn observe_property(
        &mut self,
        property: &PropertyDefinition<'a>,
        annotation: Option<&TSTypeAnnotation<'a>>,
    ) {
        let PropertyKey::StaticIdentifier(id) = &property.key else {
            return;
        };
        let declaration = source_span(id.span);
        for index in
            self.matching_target_indices(declaration, annotation, property.value.as_ref(), None)
        {
            *self.matched.entry(index).or_default() += 1;
        }
    }
}
impl<'a> Visit<'a> for Annotations<'_, 'a> {
    fn visit_class(&mut self, class: &Class<'a>) {
        self.class_homes
            .push(class.id.as_ref().map(|id| source_span(id.span)));
        walk::walk_class(self, class);
        self.class_homes.pop();
    }
    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        let PropertyKey::StaticIdentifier(key) = &method.key else {
            walk::walk_method_definition(self, method);
            return;
        };
        let declaration = authored_declaration(self.copy_origins, source_span(key.span));
        for &index in self.method_targets.get(&declaration).into_iter().flatten() {
            let binding = &self.targets[index].binding;
            if let Some(result) = &binding.method
                && returns::matches(
                    returns::Source {
                        allocator: self.allocator,
                        text: self.source,
                        copies: self.copy_origins,
                    },
                    method,
                    returns::Site {
                        class: self.class_homes.last().copied().flatten(),
                        declaration: binding.declaration,
                        home: binding.home,
                        annotation: binding.annotation,
                        proof: result,
                    },
                )
            {
                *self.matched.entry(index).or_default() += 1;
            }
        }
        walk::walk_method_definition(self, method);
    }

    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        self.observe(
            &declarator.id,
            declarator.type_annotation.as_deref(),
            declarator.init.as_ref(),
            None,
        );
        walk::walk_variable_declarator(self, declarator);
    }
    fn visit_formal_parameter(&mut self, param: &FormalParameter<'a>) {
        self.observe(&param.pattern, param.type_annotation.as_deref(), None, None);
        walk::walk_formal_parameter(self, param);
    }
    fn visit_function(&mut self, function: &Function<'a>, _: oxc_semantic::ScopeFlags) {
        self.observe_function(function, function.return_type.as_deref());
        walk::walk_function(self, function, oxc_semantic::ScopeFlags::empty());
    }
    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        self.observe_property(property, property.type_annotation.as_deref());
        walk::walk_property_definition(self, property);
    }
}

struct Print<'a> {
    allocator: &'a Allocator,
    source: &'a str,
    bindings: HashMap<BindingSite, PrintBinding>,
    class_homes: std::vec::Vec<Option<SourceSpan>>,
    copy_origins: Option<CopyOrigins>,
    projected_bindings: std::cell::RefCell<HashSet<BindingSite>>,
    track: bool,
}
impl<'a> Print<'a> {
    fn lookup(
        &self,
        declaration: SourceSpan,
        annotation: Option<&TSTypeAnnotation<'a>>,
        initializer: Option<&Expression<'a>>,
        home: Option<SourceSpan>,
    ) -> Option<&PrintBinding> {
        let declaration = authored_declaration(self.copy_origins.as_ref(), declaration);
        if let Some(target) = home.and_then(|home| {
            self.bindings.get(&BindingSite {
                declaration,
                home: Some(home),
            })
        }) {
            return Some(target);
        }
        let mut matches: std::vec::Vec<_> = self
            .bindings
            .values()
            .filter(|target| {
                target.binding.declaration == declaration
                    && retained_annotation_matches(
                        self.allocator,
                        self.source,
                        &target.binding,
                        annotation,
                        self.copy_origins.as_ref(),
                    )
                    && !initializer.is_some_and(|initializer| {
                        new_closure_class(initializer).is_some_and(|class_name| {
                            !target.classes.iter().any(|class| class == class_name)
                        })
                    })
            })
            .filter(|target| {
                home.is_none_or(|home| {
                    target.binding.home.is_none() || target.binding.home == Some(home)
                })
            })
            .collect();
        if matches.len() != 1 && home.is_some() {
            matches = self
                .bindings
                .values()
                .filter(|target| {
                    target.binding.declaration == declaration
                        && retained_annotation_matches(
                            self.allocator,
                            self.source,
                            &target.binding,
                            annotation,
                            self.copy_origins.as_ref(),
                        )
                })
                .collect();
        }
        match matches.as_slice() {
            [one] => Some(one),
            _ => None,
        }
    }

    fn project(
        &self,
        pattern: &BindingPattern<'a>,
        annotation: &mut Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
        initializer: Option<&Expression<'a>>,
        home: Option<SourceSpan>,
    ) {
        if let BindingPattern::BindingIdentifier(name) = pattern
            && let Some(target) = self.lookup(
                source_span(name.span),
                annotation.as_deref(),
                initializer,
                home,
            )
        {
            self.project_annotation(&target.binding, &target.classes, annotation);
        }
    }

    fn project_annotation(
        &self,
        binding: &Annotated,
        classes: &[String],
        annotation: &mut Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    ) {
        let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
        if let Some(slot) = binding.property {
            let Some(root) = annotation else {
                return;
            };
            let TSType::TSTypeLiteral(record) = &mut root.type_annotation else {
                return;
            };
            if !record_annotation_matches(record, slot, &binding.omitted_properties) {
                return;
            }
            for member in &mut record.members {
                let TSSignature::TSPropertySignature(field) = member else {
                    return;
                };
                let optional = field.optional;
                let Some(annotation) = &mut field.type_annotation else {
                    return;
                };
                let span = source_span(annotation.type_annotation.span());
                if span == slot {
                    annotation.type_annotation =
                        class_type(classes, binding.null, binding.undefined, &builder);
                } else if optional && binding.omitted_properties.contains(&span) {
                    // An actually omitted property has no creation site.
                    // Reuse the selected signature's printable carrier
                    // envelope, keeping the absence alternative explicit.
                    annotation.type_annotation = class_type(classes, binding.null, true, &builder);
                } else {
                    return;
                }
            }
        } else {
            let generated = class_type(classes, binding.null, binding.undefined, &builder);
            if let Some(annotation) = annotation {
                annotation.type_annotation = generated;
            } else {
                *annotation = Some(TSTypeAnnotation::boxed(SPAN, generated, &builder));
            }
        }
        if self.track {
            self.projected_bindings
                .borrow_mut()
                .insert(binding_site(binding));
        }
    }
}
fn class_type<'a>(
    classes: &[String],
    null: bool,
    undefined: bool,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> TSType<'a> {
    let mut parts = Vec::new_in(builder);
    for class in classes {
        let name = builder.allocator().alloc_str(class);
        parts.push(TSType::new_ts_type_reference(
            SPAN,
            TSTypeName::new_identifier_reference(SPAN, name, builder),
            None,
            builder,
        ));
    }
    if null {
        parts.push(TSType::new_ts_null_keyword(SPAN, builder));
    }
    if undefined {
        parts.push(TSType::new_ts_undefined_keyword(SPAN, builder));
    }
    if parts.len() == 1 {
        parts.pop().expect("one retained class")
    } else {
        TSType::new_ts_union_type(SPAN, parts, builder)
    }
}

impl<'a> VisitMut<'a> for Print<'a> {
    fn visit_class(&mut self, class: &mut Class<'a>) {
        self.class_homes
            .push(class.id.as_ref().map(|id| source_span(id.span)));
        walk_mut::walk_class(self, class);
        self.class_homes.pop();
    }
    fn visit_variable_declarator(&mut self, declarator: &mut VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(name) = &declarator.id
            && let Some(target) = self.lookup(
                source_span(name.span),
                declarator.type_annotation.as_deref(),
                declarator.init.as_ref(),
                None,
            )
        {
            self.project_annotation(
                &target.binding,
                &target.classes,
                &mut declarator.type_annotation,
            );
        }
        walk_mut::walk_variable_declarator(self, declarator);
    }
    fn visit_formal_parameter(&mut self, param: &mut FormalParameter<'a>) {
        self.project(&param.pattern, &mut param.type_annotation, None, None);
        walk_mut::walk_formal_parameter(self, param);
    }
    fn visit_function(&mut self, function: &mut Function<'a>, flags: oxc_semantic::ScopeFlags) {
        if let Some(id) = &function.id {
            let declaration = source_span(id.span);
            let home = source_span(function.span);
            let target = self
                .bindings
                .get(&BindingSite {
                    declaration,
                    home: Some(home),
                })
                .or_else(|| {
                    self.lookup(
                        declaration,
                        function.return_type.as_deref(),
                        None,
                        Some(home),
                    )
                });
            if let Some(target) = target {
                self.project_annotation(
                    &target.binding,
                    &target.classes,
                    &mut function.return_type,
                );
            }
        }
        walk_mut::walk_function(self, function, flags);
    }
    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        if let PropertyKey::StaticIdentifier(key) = &method.key {
            let declaration = source_span(key.span);
            let home = Some(source_span(method.span));
            if let Some(target) = self.bindings.get(&BindingSite { declaration, home })
                && let Some(result) = &target.binding.method
                && returns::matches(
                    returns::Source {
                        allocator: self.allocator,
                        text: self.source,
                        copies: self.copy_origins.as_ref(),
                    },
                    method,
                    returns::Site {
                        class: self.class_homes.last().copied().flatten(),
                        declaration: target.binding.declaration,
                        home: target.binding.home,
                        annotation: target.binding.annotation,
                        proof: result,
                    },
                )
            {
                self.project_annotation(
                    &target.binding,
                    &target.classes,
                    &mut method.value.return_type,
                );
            }
        }
        walk_mut::walk_method_definition(self, method);
    }

    fn visit_property_definition(&mut self, property: &mut PropertyDefinition<'a>) {
        if let PropertyKey::StaticIdentifier(id) = &property.key {
            let declaration = source_span(id.span);
            if let Some(target) = self.lookup(
                declaration,
                property.type_annotation.as_deref(),
                property.value.as_ref(),
                None,
            ) {
                self.project_annotation(
                    &target.binding,
                    &target.classes,
                    &mut property.type_annotation,
                );
            }
        }
        walk_mut::walk_property_definition(self, property);
    }
}
