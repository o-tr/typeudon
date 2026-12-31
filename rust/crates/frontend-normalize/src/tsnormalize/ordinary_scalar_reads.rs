//! Transfer an occurrence-time checked scalar value only across exact retained or certified copied AST allocations.
//! A changed tree is proved in its actual statement order: inserting unrelated siblings does
//! not erase a valid proof, but moving a read ahead of its declaration, into a hoisted function,
//! or rebinding/arbitrarily cloning it cannot inherit one. Module reads additionally rest on the checker's
//! existing module-evaluation proof; we still require the actual retained declaration before
//! the read's enclosing statement, not a global definition lookup.
use super::capture_transport::CaptureOrigins;
use super::certified_read_copies::{HeldHome, HeldKind};
use super::lexical_identity::{LexicalDeclaration, resolved_read};
use super::lexical_timeline::initialized_reads;
use super::*;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use typeudon_frontend_registration::{
    check::OrdinaryScalarSource,
    site::{Expr as CheckedExpr, Ident, Site},
};
use typeudon_hir::constant::Constant;
use typeudon_semantics::constant::{evaluate_closed_ordinary_source, evaluate_ordinary_source};

#[derive(Default)]
pub struct SourceReads<'a>(
    HashMap<Address, Witness>,
    HashSet<HeldHome>,
    HashMap<Address, String>,
    std::marker::PhantomData<&'a Allocator>,
);

#[derive(Clone)]
struct Witness {
    declaration: Address,
    declaration_site: Site<Ident>,
    read_site: Site<Ident>,
    value: Constant,
}

#[derive(Default)]
pub(super) struct RetainedReads(
    HashMap<Address, Witness>,
    HashSet<Address>,
    HashMap<(crate::hir::FunctionId, usize), (Address, Constant)>,
);

impl RetainedReads {
    pub(super) fn capture_parameter(
        &self,
        function: crate::hir::FunctionId,
        ordinal: usize,
    ) -> Option<(Address, &Constant)> {
        let (address, value) = self.2.get(&(function, ordinal))?;
        Some((*address, value))
    }

    pub(super) fn contains_binding(&self, address: Address) -> bool {
        self.1.contains(&address)
    }
    pub(super) fn value(
        &self,
        read: &IdentifierReference<'_>,
        binding: Address,
    ) -> Option<&Constant> {
        let witness = self.0.get(&read.unstable_address())?;
        (witness.declaration == binding).then_some(&witness.value)
    }
}

fn unique<K: Eq + std::hash::Hash>(map: &mut HashMap<K, Option<Address>>, key: K, value: Address) {
    map.entry(key)
        .and_modify(|slot| *slot = None)
        .or_insert(Some(value));
}

struct SourceSites<'s> {
    checked: &'s CheckedSource,
    wanted_initializers: HashMap<Site<Ident>, Option<Site<CheckedExpr>>>,
    closed_values: HashMap<Site<Ident>, Option<Constant>>,
    wanted_reads:
        &'s HashMap<Site<Ident>, typeudon_frontend_registration::check::OrdinaryScalarRead>,
    wanted_declarations: HashSet<Site<Ident>>,
    reads: HashMap<Site<Ident>, Option<Address>>,
    undefined: HashMap<Site<Ident>, Option<(Address, String)>>,
    declarations: HashMap<Site<Ident>, Option<Address>>,
    held_homes: HashSet<HeldHome>,
    list_depth: u32,
}

impl<'a> Visit<'a> for SourceSites<'_> {
    fn visit_statements(&mut self, statements: &oxc_allocator::Vec<'a, Statement<'a>>) {
        let kind = if self.list_depth == 0 {
            HeldKind::Module
        } else {
            HeldKind::Local
        };
        self.list_depth += 1;
        for statement in statements {
            if let Statement::VariableDeclaration(declaration) = statement
                && declaration.kind == VariableDeclarationKind::Const
            {
                self.held_homes.extend(
                    declaration
                        .declarations
                        .iter()
                        .filter_map(|declaration| HeldHome::of(declaration, kind)),
                );
            } else if kind == HeldKind::Module
                && let Statement::FunctionDeclaration(function) = statement
                && let Some(home) = HeldHome::hoisted(function)
            {
                self.held_homes.insert(home);
            }
            self.visit_statement(statement);
        }
        self.list_depth -= 1;
    }

    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(binding) = &declarator.id {
            let site = Site::of_oxc_binding(binding);
            if let Some(Some(expected)) = self.wanted_initializers.get(&site) {
                let value = declarator
                    .init
                    .as_ref()
                    .filter(|initializer| Site::of_oxc_expr(initializer) == *expected)
                    .and_then(|initializer| {
                        evaluate_closed_ordinary_source(initializer, &mut |node| {
                            self.checked.ordinary_source_constant_operand(node)
                        })
                    })
                    .filter(|value| {
                        matches!(
                            value,
                            Constant::Number(_) | Constant::Boolean(_) | Constant::String(_)
                        )
                    });
                // The declaration is visited once, regardless of how many reads need its value.
                // Ambiguous duplicate source declarations cannot contribute a receipt.
                self.closed_values
                    .entry(site)
                    .and_modify(|slot| *slot = None)
                    .or_insert(value);
            }
        }
        walk::walk_variable_declarator(self, declarator);
    }

    fn visit_identifier_reference(&mut self, read: &IdentifierReference<'a>) {
        let site = Site::of_oxc_ident(read);
        if self.wanted_reads.contains_key(&site) {
            unique(&mut self.reads, site, read.unstable_address());
        }
        if self.checked.references.undefined_references.contains(&site) {
            self.undefined
                .entry(site)
                .and_modify(|witness| *witness = None)
                .or_insert(Some((read.unstable_address(), read.name.to_string())));
        }
    }
    fn visit_binding_identifier(&mut self, declaration: &BindingIdentifier<'a>) {
        let site = Site::of_oxc_binding(declaration);
        if self.wanted_declarations.contains(&site) {
            unique(&mut self.declarations, site, declaration.unstable_address());
        }
    }
}

/// Evaluate dependencies in source order. A read must have its own original
/// declaration and occurrence, and a computed dependency must already be
/// complete. No provisional value is visible to a cycle or a forward read.
/// These values never become general substitution receipts.
struct FieldValues<'s, 'c> {
    sites: &'s SourceSites<'c>,
    reads: &'s HashMap<Address, Witness>,
    computed: HashMap<Site<Ident>, Constant>,
    // A short chain of shared strings can expand exponentially when substituted.
    remaining_units: usize,
}

impl FieldValues<'_, '_> {
    fn value(&self, site: Site<Ident>) -> Option<&Constant> {
        let read = self.sites.reads.get(&site).copied().flatten()?;
        let fact = self.sites.wanted_reads.get(&site)?;
        let declaration = self
            .sites
            .declarations
            .get(&fact.declaration)
            .copied()
            .flatten()?;
        if let Some(witness) = self.reads.get(&read) {
            return (witness.declaration == declaration).then_some(&witness.value);
        }
        self.computed.get(&fact.declaration)
    }
}

impl<'a> Visit<'a> for FieldValues<'_, '_> {
    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        walk::walk_variable_declarator(self, declarator);
        let BindingPattern::BindingIdentifier(binding) = &declarator.id else {
            return;
        };
        let site = Site::of_oxc_binding(binding);
        let mut remaining = self.remaining_units;
        if let Some(Some(expected)) = self.sites.wanted_initializers.get(&site)
            && let Some(None) = self.sites.closed_values.get(&site)
            && let Some(initializer) = &declarator.init
            && Site::of_oxc_expr(initializer) == *expected
            && let Some(value) = evaluate_ordinary_source(
                initializer,
                &mut |node| self.sites.checked.ordinary_source_constant_operand(node),
                &mut |node| {
                    let Expression::Identifier(read) = node else {
                        return None;
                    };
                    let site = Site::of_oxc_ident(read);
                    let fact = self.sites.wanted_reads.get(&site)?;
                    if fact.declaration.end() > site.start()
                        || self.sites.reads.get(&site) != Some(&Some(read.unstable_address()))
                    {
                        return None;
                    }
                    let value = self.value(site)?;
                    if let Constant::String(units) = value {
                        remaining = remaining.checked_sub(units.len())?;
                    }
                    Some(value.clone())
                },
            )
        {
            self.remaining_units = remaining;
            self.computed.insert(site, value);
        }
    }
}

impl<'a> SourceReads<'a> {
    /// Consume source-only facts before any rewrite. Each source site must identify exactly one
    /// original read and binding allocation; facts for dropped or synthetic sites cannot issue a
    /// receipt, and no later span lookup can revive one.
    pub fn capture(program: &Program<'a>, checked: &mut CheckedSource) -> Self {
        let facts = std::mem::take(&mut checked.literals.ordinary_scalar_reads);
        let mut field_constants = HashMap::default();
        if facts.is_empty() && checked.references.undefined_references.is_empty() {
            return Self::default();
        }
        let mut wanted_initializers = HashMap::default();
        for fact in facts.values() {
            if let OrdinaryScalarSource::ClosedInitializer(site) = &fact.value {
                wanted_initializers
                    .entry(fact.declaration)
                    .and_modify(|existing| {
                        if *existing != Some(*site) {
                            *existing = None;
                        }
                    })
                    .or_insert(Some(*site));
            }
        }
        let mut sites = SourceSites {
            checked,
            wanted_initializers,
            closed_values: HashMap::default(),
            wanted_reads: &facts,
            wanted_declarations: facts.values().map(|fact| fact.declaration).collect(),
            reads: HashMap::default(),
            undefined: HashMap::default(),
            declarations: HashMap::default(),
            held_homes: HashSet::default(),
            list_depth: 0,
        };
        sites.visit_program(program);
        let mut reads = HashMap::default();
        for (site, fact) in &facts {
            let (Some(Some(read)), Some(Some(declaration))) = (
                sites.reads.get(site),
                sites.declarations.get(&fact.declaration),
            ) else {
                continue;
            };
            use typeudon_frontend_registration::check::variants::TagLiteral;
            let value = match &fact.value {
                OrdinaryScalarSource::Held(TagLiteral::Number(bits)) => {
                    Constant::Number(f64::from_bits(*bits))
                }
                OrdinaryScalarSource::Held(TagLiteral::Boolean(value)) => Constant::Boolean(*value),
                OrdinaryScalarSource::Held(TagLiteral::String(units)) => {
                    Constant::String(units.clone())
                }
                OrdinaryScalarSource::ClosedInitializer(_) => {
                    let Some(Some(value)) = sites.closed_values.get(&fact.declaration) else {
                        continue;
                    };
                    value.clone()
                }
            };
            // Field initialization has its own construction-time proof. Share the
            // original value only after matching both the read and its declaration.
            if fact.ordinary_field {
                field_constants.insert(*site, value.clone());
            }
            reads.insert(
                *read,
                Witness {
                    declaration: *declaration,
                    declaration_site: fact.declaration,
                    read_site: *site,
                    value,
                },
            );
        }
        if facts
            .iter()
            .any(|(site, fact)| fact.ordinary_field && !field_constants.contains_key(site))
        {
            let mut values = FieldValues {
                sites: &sites,
                reads: &reads,
                computed: HashMap::default(),
                remaining_units: typeudon_hir::constant::FOLDED_STRING_LIMIT,
            };
            values.visit_program(program);
            for (site, fact) in &facts {
                if fact.ordinary_field
                    && !field_constants.contains_key(site)
                    && let Some(value) = values.value(*site)
                {
                    field_constants.insert(*site, value.clone());
                }
            }
        }
        let source = Self(
            reads,
            if facts.is_empty() {
                HashSet::default()
            } else {
                sites.held_homes
            },
            sites.undefined.into_values().flatten().collect(),
            std::marker::PhantomData,
        );
        checked.literals.ordinary_field_constants = field_constants;
        source
    }

    /// The checker selected its intrinsic singleton at this original read allocation.
    /// A clone, another allocation with the same span, or a renamed retained read cannot use it.
    pub fn undefined_read(&self, read: &IdentifierReference<'_>) -> bool {
        self.2
            .get(&read.unstable_address())
            .is_some_and(|name| name == read.name.as_str())
    }

    /// The original checked scalar occurrence's declaration allocation, not its value. A move
    /// must independently prove this binding is initialized and resolved in the actual trees.
    pub(super) fn declaration(&self, address: Address) -> Option<Address> {
        self.0.get(&address).map(|witness| witness.declaration)
    }

    /// The checked source identity for a retained read, independent of its eventual copy.
    pub(super) fn capture_sites(&self, address: Address) -> Option<(Site<Ident>, Site<Ident>)> {
        let witness = self.0.get(&address)?;
        Some((witness.declaration_site, witness.read_site))
    }

    /// The existing checker literal-elision receipt, intersected with the exact
    /// original ordinary read and its original declaration allocation.
    pub(super) fn elided_literal(
        &self,
        address: Address,
        checked: &CheckedSource,
    ) -> Option<&Constant> {
        let witness = self.0.get(&address)?;
        let site = witness.declaration_site;
        (site.instance() == 0
            && checked
                .function_tags
                .literal_constants
                .contains(&crate::check::SourceOffset(site.start())))
        .then_some(&witness.value)
    }

    pub(super) fn elided_literal_reads(
        &self,
        checked: &CheckedSource,
    ) -> HashMap<Address, Address> {
        self.0
            .iter()
            .filter_map(|(&read, witness)| {
                self.elided_literal(read, checked)?;
                Some((read, witness.declaration))
            })
            .collect()
    }

    pub(super) fn captured_declarations(&self) -> HashSet<Address> {
        self.0.values().map(|witness| witness.declaration).collect()
    }

    pub(super) fn held_home(&self, declaration: &VariableDeclarator<'_>, kind: HeldKind) -> bool {
        HeldHome::of(declaration, kind).is_some_and(|home| self.1.contains(&home))
    }

    pub(super) fn hoisted_home(&self, function: &oxc_allocator::Box<'_, Function<'_>>) -> bool {
        HeldHome::hoisted(function).is_some_and(|home| self.1.contains(&home))
    }

    pub(super) fn retain(
        mut self,
        program: &Program<'a>,
        scoping: &Scoping,
        copies: &super::certified_read_copies::ReadCopies,
        capture_origins: &CaptureOrigins,
    ) -> RetainedReads {
        if self.0.is_empty() {
            return RetainedReads::default();
        }
        copies.extend(&mut self.0, &self.1);
        // Only the actual capture arguments minted by the complete local lift
        // may reuse the original immutable declaration's checked value.
        let mut origins: HashMap<Address, Option<Witness>> = HashMap::default();
        if !capture_origins.parameters.is_empty() {
            for witness in self.0.values() {
                origins
                    .entry(witness.declaration)
                    .and_modify(|old| {
                        if old.as_ref().is_some_and(|old| {
                            !typeudon_hir::constant::same_ordinary_scalar(
                                &old.value,
                                &witness.value,
                            )
                        }) {
                            *old = None;
                        }
                    })
                    .or_insert_with(|| Some(witness.clone()));
            }
            for (&read, declaration) in &capture_origins.arguments {
                if let Some(Some(witness)) =
                    declaration.and_then(|declaration| origins.get(&declaration))
                {
                    self.0.entry(read).or_insert_with(|| witness.clone());
                }
            }
        }
        let CaptureBindings {
            reads: captured_reads,
            values: captured_values,
            ..
        } = CaptureBindings::of(program, scoping, capture_origins, &origins, &self.0);
        let proved = initialized_reads(
            program,
            scoping,
            self.0.values().map(|w| w.declaration).collect(),
            |address, _| self.0.contains_key(&address),
            |read| self.undefined_read(read),
        );
        let mut retained: HashMap<_, _> = proved
            .into_iter()
            .filter_map(|(address, declaration)| {
                self.0
                    .remove(&address)
                    .filter(|witness| witness.declaration == declaration.declaration)
                    .map(|witness| (address, witness))
            })
            .collect();
        retained.extend(captured_reads);
        let declarations = retained
            .values()
            .map(|witness| witness.declaration)
            .collect();
        RetainedReads(retained, declarations, captured_values)
    }
}

/// Current generated parameter identity and its original immutable source binding.
#[derive(Clone)]
struct ParameterProof {
    declaration: LexicalDeclaration,
    address: Address,
    origin: Address,
    value: Constant,
}

struct CaptureBindings<'s> {
    scoping: &'s Scoping,
    origins: &'s CaptureOrigins,
    originals: &'s HashMap<Address, Option<Witness>>,
    witnesses: &'s HashMap<Address, Witness>,
    scopes: std::vec::Vec<Option<ScopeId>>,
    parameters: HashMap<SymbolId, Option<ParameterProof>>,
    reads: HashMap<Address, Witness>,
    values: HashMap<(crate::hir::FunctionId, usize), (Address, Constant)>,
}

impl<'s> CaptureBindings<'s> {
    fn of(
        program: &Program<'_>,
        scoping: &'s Scoping,
        origins: &'s CaptureOrigins,
        originals: &'s HashMap<Address, Option<Witness>>,
        witnesses: &'s HashMap<Address, Witness>,
    ) -> Self {
        let mut this = Self {
            scoping,
            origins,
            originals,
            witnesses,
            scopes: std::vec::Vec::new(),
            parameters: HashMap::default(),
            reads: HashMap::default(),
            values: HashMap::default(),
        };
        if !originals.is_empty() {
            this.visit_program(program);
        }
        this
    }
}

impl<'a> Visit<'a> for CaptureBindings<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        if LexicalDeclaration::of_function(function, self.scoping).is_some()
            && let (Some(id), Some(scope)) = (&function.id, function.scope_id.get())
        {
            for (ordinal, parameter) in function.params.items.iter().enumerate() {
                let Some((declaration, retained)) = self.origins.retained_parameter(
                    crate::hir::FunctionId(id.span.start),
                    parameter,
                    ordinal,
                    scope,
                    self.scoping,
                ) else {
                    continue;
                };
                let address = retained.address;
                let origin = retained.origin;
                let Some(Some(witness)) = self.originals.get(&origin.declaration) else {
                    continue;
                };
                let proof = ParameterProof {
                    declaration,
                    address,
                    origin: origin.declaration,
                    value: witness.value.clone(),
                };
                self.parameters
                    .entry(declaration.symbol)
                    .and_modify(|old| *old = None)
                    .or_insert(Some(proof));
                self.values
                    .insert((origin.function, ordinal), (address, witness.value.clone()));
            }
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_identifier_reference(&mut self, read: &IdentifierReference<'a>) {
        let address = read.unstable_address();
        if let Some(witness) = self.witnesses.get(&address)
            && let Some(scope) = self.scopes.last().copied().flatten()
            && let Some(id) = read.reference_id.get()
            && let Some(actual) = resolved_read(read, id, scope, self.scoping)
            && let Some(Some(parameter)) = self.parameters.get(&actual.symbol)
            && actual.node == parameter.declaration.node
            && witness.declaration == parameter.origin
            && typeudon_hir::constant::same_ordinary_scalar(&witness.value, &parameter.value)
        {
            let mut witness = witness.clone();
            witness.declaration = parameter.address;
            self.reads.insert(address, witness);
        }
    }
}
