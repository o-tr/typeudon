//! Local functions that are only called are functions of the module.
//!
//! `const add = (v: number) => v * scale + base;` and `function down(n: number) {...}` inside a
//! function, read only as the callee of plain calls, are never values: no object has to stand
//! for them. The body becomes a function of the module whose leading parameters are the variables
//! it captures, and every call passes them. A function that calls another
//! lifted function takes what that one needs, so the captures of functions that call each other
//! are the union of theirs. Why not the object form (`closure_views`) for these too: a class per
//! function costs an object and an indirect call for a name that is never passed on.
//!
//! Rebuilding scoping after the move binds ordinary reads to same-named parameters.
//! A shadowed forwarding slot needs a fresh name for both its exact direct reads
//! and the arguments it supplies to other lifted functions.
//! The module functions are written as text and parsed at an offset past everything the checker
//! numbered, as `closure_views` does, so that no node of them can hit a fact of the source.
use super::capture_transport::{CaptureOrigins, ParameterOrigin};
use super::lexical_identity::{LexicalDeclaration, resolved_direct_call, resolved_read};
use super::*;
use crate::check::{
    ClosureCapture, LocalFunction, MethodSignature, ParameterSignature, ReturnKind, SourceSpan,
};
use crate::hir::FunctionId;
use oxc_allocator::{Address, GetAddress, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use oxc_span::{GetSpan, SourceType};
use oxc_syntax::reference::ReferenceId;
use typeudon_frontend_registration::site::{
    Ident, InstancePosition, InstanceSpan, Site as CheckedSite,
};
use typeudon_frontend_registration::statement_order::{
    DeclarationEntry, StatementOrder, initialized_declaration, iteration_declaration,
};
use typeudon_frontend_support::lift_plan;
pub(super) mod capture_projection;
mod nominal_homes;
mod observations;

/// A local function that may be lifted.
struct Candidate {
    symbol: SymbolId,
    key: InstanceSpan,
    /// The whole declaration statement.
    statement: Span,
    /// The function's own scope.
    scope: ScopeId,
    /// A declaration is hoisted; a function expression is read after it is declared.
    hoisted: bool,
    // The actual retained variable identifier and whether it carries an authored contextual
    // signature. The latter is not the same as the function expression's own annotation.
    binding: Option<(Address, bool)>,
}

type Site = lift_plan::Site;

/// `const copy = original;`, which only names another binding.
struct Copy {
    symbol: SymbolId,
    /// The read of the original that initializes the copy.
    init: ReferenceId,
    /// The whole declaration statement.
    statement: Span,
}

#[derive(Default)]
struct SourceCaptureDeclarations {
    scalar: HashSet<Address>,
    tagged_cells: HashSet<InstancePosition>,
}

struct Finder<'s, 'a> {
    allocator: &'a Allocator,
    source_text: Option<&'a str>,
    guarded_caller_sites: HashSet<InstanceSpan>,
    retained_guarded_callers: HashMap<InstanceSpan, Option<SymbolId>>,
    literals: super::literal_substitution::CapturedLiterals<'a>,
    scoping: &'s Scoping,
    facts: &'s HashMap<InstanceSpan, LocalFunction>,
    checked: &'s CheckedSource,
    /// The functions that a signature holds as values: they are captured, not lifted.
    values: HashSet<InstanceSpan>,
    scopes: std::vec::Vec<ScopeId>,
    execution: Option<ScopeId>,
    order: StatementOrder,
    initialization: HashMap<SymbolId, lift_plan::Initialization>,
    initializing: Option<lift_plan::Initialization>,
    body_entry: Option<(Address, SymbolId)>,
    declaration_entry: Option<(Span, lift_plan::Initialization)>,
    immediate: HashMap<ScopeId, Site>,
    record_entry_spans: HashSet<InstanceSpan>,
    record_bodies: HashMap<InstanceSpan, Option<(ScopeId, ScopeId)>>,
    record_calls: HashMap<InstanceSpan, Option<(InstanceSpan, Site)>>,
    held_entries: HashMap<ScopeId, std::vec::Vec<Site>>,
    late_accesses: HashMap<SymbolId, std::vec::Vec<Site>>,
    deferred_execution: HashSet<ScopeId>,
    candidates: std::vec::Vec<Candidate>,
    copies: std::vec::Vec<Copy>,
    /// The accepted copies by the candidate they name.
    names: HashMap<SymbolId, std::vec::Vec<SymbolId>>,
    sites: HashMap<SymbolId, std::vec::Vec<Site>>,
    callee_references: HashSet<ReferenceId>,
    exact_calls: HashSet<ReferenceId>,
    exact_bindings: HashSet<SymbolId>,
    repeated_bindings: HashSet<u32>,
    /// Every read of a variable, with its actual semantic occurrence.
    reads: std::vec::Vec<lift_plan::Read>,
    erased_reads: HashMap<ReferenceId, (ScopeId, super::enums::DirectRead)>,
    enum_references: HashMap<ReferenceId, nominal_homes::TypeReferenceReceipt>,
    type_home_references: HashMap<ReferenceId, nominal_homes::TypeReferenceReceipt>,
    type_value_references: HashMap<ReferenceId, nominal_homes::TypeValueReference>,
    root_binding_sites:
        HashMap<CheckedSite<typeudon_frontend_registration::site::Ident>, Option<(SymbolId, Span)>>,
    root_type_sites: HashSet<CheckedSite<typeudon_frontend_registration::site::Ident>>,
    type_queries: lexical_queries::Queries,
    ambiguous_type_homes: HashSet<ReferenceId>,
    type_home_declarations: HashMap<SymbolId, std::vec::Vec<nominal_homes::TypeOnlyFragment>>,
    invalid_type_homes: HashSet<SymbolId>,
    reverse_reads: HashMap<ReferenceId, (ScopeId, super::enums::ReverseRead)>,
    ambiguous_erased: HashSet<ReferenceId>,
    deferred_reads: HashMap<ReferenceId, (ScopeId, super::enums::DeferredEnumRead)>,
    enum_fragments: HashMap<SymbolId, std::vec::Vec<lift_plan::EnumFragment>>,
    invalid_fragments: HashSet<SymbolId>,
    enum_inventory: Option<super::enums::EnumInventory>,
    /// The functions declared inside another function, whatever they are read as.
    functionish: HashSet<SymbolId>,
    /// The end of the declaration that initializes each variable.
    declared_end: HashMap<SymbolId, u32>,
    /// The name of each binding, by the start of its identifier.
    bindings: HashMap<u32, (SymbolId, String)>,
    binding_addresses: HashMap<u32, Option<Address>>,
    source_declarations: SourceCaptureDeclarations,
    /// A copied generated declaration cannot authenticate a unique capture binding.
    ambiguous_generated: HashSet<u32>,
    initialized_at: Option<u32>,
    /// Whether a generator still in the program is one no pass writes out. The lowering refuses
    /// it, and a copy of its body keeps its spans, which name one function only.
    generators_left: bool,
    in_generator: u32,
}

impl<'s, 'a> Finder<'s, 'a> {
    fn new(
        allocator: &'a Allocator,
        scoping: &'s Scoping,
        facts: &'s HashMap<InstanceSpan, LocalFunction>,
        checked: &'s CheckedSource,
        values: HashSet<InstanceSpan>,
        source_declarations: SourceCaptureDeclarations,
        select: Select,
    ) -> Self {
        Finder {
            allocator,
            source_text: None,
            guarded_caller_sites: if select == Select::Rest {
                checked
                    .function_tags
                    .narrowed_capture_projections
                    .values()
                    .flatten()
                    .flat_map(|proof| &proof.guarded_calls)
                    .map(|call| call.caller)
                    .collect()
            } else {
                HashSet::default()
            },
            retained_guarded_callers: HashMap::default(),
            literals: super::literal_substitution::CapturedLiterals::default(),
            scoping,
            facts,
            checked,
            values,
            scopes: std::vec::Vec::new(),
            execution: Some(scoping.root_scope_id()),
            order: StatementOrder::default(),
            initialization: HashMap::default(),
            initializing: None,
            body_entry: None,
            declaration_entry: None,
            immediate: HashMap::default(),
            record_entry_spans: checked
                .function_tags
                .record_callable_entrances
                .values()
                .flatten()
                .map(|(call, _)| *call)
                .collect(),
            record_bodies: HashMap::default(),
            record_calls: HashMap::default(),
            held_entries: HashMap::default(),
            late_accesses: HashMap::default(),
            deferred_execution: HashSet::default(),
            candidates: std::vec::Vec::new(),
            copies: std::vec::Vec::new(),
            names: HashMap::default(),
            sites: HashMap::default(),
            callee_references: HashSet::default(),
            exact_calls: HashSet::default(),
            exact_bindings: HashSet::default(),
            repeated_bindings: HashSet::default(),
            reads: std::vec::Vec::new(),
            erased_reads: HashMap::default(),
            enum_references: HashMap::default(),
            type_home_references: HashMap::default(),
            type_value_references: HashMap::default(),
            root_binding_sites: HashMap::default(),
            root_type_sites: HashSet::default(),
            type_queries: lexical_queries::Queries::default(),
            ambiguous_type_homes: HashSet::default(),
            type_home_declarations: HashMap::default(),
            invalid_type_homes: HashSet::default(),
            reverse_reads: HashMap::default(),
            ambiguous_erased: HashSet::default(),
            deferred_reads: HashMap::default(),
            enum_fragments: HashMap::default(),
            invalid_fragments: HashSet::default(),
            enum_inventory: None,
            functionish: HashSet::default(),
            declared_end: HashMap::default(),
            bindings: HashMap::default(),
            binding_addresses: HashMap::default(),
            source_declarations,
            ambiguous_generated: HashSet::default(),
            initialized_at: None,
            generators_left: select == Select::Rest,
            in_generator: 0,
        }
    }

    /// A checker flow receipt cannot survive an unrelated control-flow
    /// rewrite. Reuse the exact retained statement authority for the whole
    /// selected caller body, and bind it to this actual semantic function.
    fn record_guarded_caller(
        &mut self,
        statement: &Statement<'a>,
        function: Span,
        symbol: Option<SymbolId>,
    ) {
        let Some(key) = InstanceSpan::from_oxc(function) else {
            return;
        };
        if !self.guarded_caller_sites.contains(&key) {
            return;
        }
        let span = statement.span();
        let retained = (key.start.instance == 0
            && self.source_text.is_some_and(|source| {
                super::retained_source::statement_matches(
                    self.allocator,
                    source,
                    SourceSpan {
                        start: span.start,
                        end: span.end,
                    },
                    statement,
                    true,
                )
            }))
        .then_some(symbol)
        .flatten();
        self.retained_guarded_callers
            .entry(key)
            .and_modify(|known| *known = None)
            .or_insert(retained);
    }
}

impl Finder<'_, '_> {
    fn record_held_body(&mut self, span: Span, scope: Option<ScopeId>) {
        if let Some(span) = InstanceSpan::from_oxc(span)
            && span.start.instance == 0
            && self
                .checked
                .function_tags
                .record_callable_entrances
                .contains_key(&span)
        {
            let current = scope.zip(self.execution);
            self.record_bodies
                .entry(span)
                .and_modify(|known| *known = None)
                .or_insert(current);
        }
    }

    /// The current tree must contain the one authored body and every exact
    /// source call/callee occurrence. A missing or repeated occurrence never
    /// becomes a certificate of zero calls after an earlier rewrite.
    fn finish_record_entries(&mut self) {
        for (body, entries) in &self.checked.function_tags.record_callable_entrances {
            let Some(&Some((scope, owner))) = self.record_bodies.get(body) else {
                continue;
            };
            if scope == owner
                || self.deferred_execution.contains(&scope)
                || !self
                    .scoping
                    .scope_ancestors(scope)
                    .any(|ancestor| ancestor == owner)
            {
                continue;
            }
            let Some(sites) = entries
                .iter()
                .map(|(call, callee)| {
                    let (actual, site) = self.record_calls.get(call)?.as_ref()?;
                    (*actual == *callee && site.execution == Some(owner)).then_some(*site)
                })
                .collect::<Option<std::vec::Vec<_>>>()
            else {
                continue;
            };
            self.held_entries.insert(scope, sites);
        }
    }

    /// Convert exactly the occurrences selected by the final invocation proof into materialization
    /// receipts before traversal changes any scope or moves a function body.
    fn take_required_enum_reads(
        &mut self,
        initialized: HashSet<ReferenceId>,
        deferred: HashMap<ReferenceId, usize>,
    ) -> anyhow::Result<HashMap<ReferenceId, super::enums::DirectRead>> {
        let mut required = HashMap::default();
        for (reference, prefix) in initialized
            .into_iter()
            .map(|id| (id, None))
            .chain(deferred.into_iter().map(|(id, prefix)| (id, Some(prefix))))
        {
            let proof = match prefix {
                None => self.erased_reads.remove(&reference).map(|(_, proof)| proof),
                Some(prefix) => self
                    .deferred_reads
                    .remove(&reference)
                    .and_then(|(_, proof)| {
                        let starts: std::vec::Vec<_> = self
                            .enum_fragments
                            .get(&proof.symbol())?
                            .iter()
                            .map(|fragment| fragment.span.start)
                            .collect();
                        proof
                            .resolve(self.enum_inventory.as_ref()?, &starts, prefix)
                            .map(super::enums::DirectRead::Static)
                    }),
            };
            let Some(proof) = proof else {
                typeudon_hir::bail_unsupported!(
                    "a local function enum read could not be authenticated before lifting"
                );
            };
            required.insert(reference, proof);
        }
        Ok(required)
    }

    /// Validate the common enum inventory only if this census found a deferred or reverse
    /// occurrence that needs it. Static receipts need no extra declaration walk.
    fn complete_enum_inventory(&mut self, program: &mut Program<'_>) {
        self.enum_inventory = super::enums::lift_inventory(
            program,
            self.checked,
            !self.deferred_reads.is_empty()
                || !self.reverse_reads.is_empty()
                || nominal_homes::has_type_reads(self),
        );
        if let Some(inventory) = &self.enum_inventory {
            for (reference, (scope, proof)) in std::mem::take(&mut self.reverse_reads) {
                if !self.ambiguous_erased.contains(&reference)
                    && let Some(proof) = proof.validate(inventory, &self.literals, self.scoping)
                    && self
                        .erased_reads
                        .insert(reference, (scope, proof))
                        .is_some()
                {
                    self.erased_reads.remove(&reference);
                    self.ambiguous_erased.insert(reference);
                }
            }
        }
    }

    fn retain_ordered_enum_fragments(&mut self) {
        self.enum_fragments.retain(|symbol, fragments| {
            fragments.sort_by_key(|fragment| fragment.span.start);
            !self.invalid_fragments.contains(symbol)
                && fragments
                    .windows(2)
                    .all(|pair| pair[0].span.end <= pair[1].span.start)
        });
    }

    fn consider(
        &mut self,
        symbol: Option<SymbolId>,
        statement: Span,
        function: Span,
        scope: Option<ScopeId>,
        hoisted: bool,
        binding: Option<(Address, bool)>,
    ) {
        let (Some(symbol), Some(scope)) = (symbol, scope) else {
            return;
        };
        let Some(key) = InstanceSpan::from_oxc(function) else {
            return;
        };
        // Why not one inside a generator: see `generators_left`. Its reads and calls are still
        // recorded, so the functions around it are lifted as if it were lifted too.
        if self.in_generator > 0 {
            return;
        }
        // A declaration of the module is a function of it already.
        if hoisted && self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id()
            || self.scoping.symbol_is_mutated(symbol)
            || !self.facts.contains_key(&key)
        {
            return;
        }
        self.candidates.push(Candidate {
            symbol,
            key,
            statement,
            scope,
            hoisted,
            binding,
        });
    }
}

/// A synthesized declaration is ordered by its retained AST statement, not by its
/// synthetic span. Authenticate both binding and initializer against the issuer's receipt.
fn generated_initialized_copy(
    declarator: &VariableDeclarator<'_>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> bool {
    let BindingPattern::BindingIdentifier(id) = &declarator.id else {
        return false;
    };
    let Some(origin) = checked
        .locals
        .generated_initialized_copies
        .get(&CheckedSite::of_oxc_binding(id))
    else {
        return false;
    };
    if id.symbol_id.get().is_none_or(|symbol| {
        !scoping.symbol_flags(symbol).is_const_variable() || scoping.symbol_is_mutated(symbol)
    }) {
        return false;
    }
    let Some(Expression::Identifier(initializer)) = &declarator.init else {
        return false;
    };
    initializer
        .reference_id
        .get()
        .and_then(|reference| {
            let reference = scoping.get_reference(reference);
            if !reference.is_read() || reference.is_write() {
                return None;
            }
            reference.symbol_id()
        })
        .is_some_and(|symbol| {
            CheckedSite::of_oxc_ident_span(scoping.symbol_span(symbol)) == *origin
        })
}

impl<'a> Visit<'a> for Finder<'_, 'a> {
    fn visit_program(&mut self, program: &Program<'a>) {
        self.source_text = Some(program.source_text);
        walk::walk_program(self, program);
    }

    fn enter_scope(
        &mut self,
        _: oxc_syntax::scope::ScopeFlags,
        scope_id: &std::cell::Cell<Option<ScopeId>>,
    ) {
        self.scopes.push(
            scope_id
                .get()
                .unwrap_or_else(|| self.scoping.root_scope_id()),
        );
    }

    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_statement(&mut self, statement: &Statement<'a>) {
        // The iterable still runs in the head binding's TDZ. Only the exact body
        // occurrence and its descendants can use the per-iteration initialization.
        let outer = self.body_entry.take();
        let body_list = outer.and_then(|(body, symbol)| {
            if statement.address() != body {
                return None;
            }
            let list = self.order.enter_list();
            let position = self.order.enter_statement(list, 0, statement.span().start);
            self.initialization
                .insert(symbol, lift_plan::Initialization::Entry(position));
            Some(list)
        });
        self.body_entry = iteration_declaration(statement, self.scoping)
            .map(|(body, declaration)| (body.address(), declaration.symbol));
        walk::walk_statement(self, statement);
        self.body_entry = outer;
        if let Some(list) = body_list {
            self.order.exit_list(list);
        }
    }

    fn visit_statements(&mut self, statements: &oxc_allocator::Vec<'a, Statement<'a>>) {
        for statement in statements {
            match statement {
                Statement::FunctionDeclaration(function) if function.body.is_some() => {
                    self.consider(
                        function.id.as_ref().and_then(|id| id.symbol_id.get()),
                        statement.span(),
                        function.span,
                        function.scope_id.get(),
                        true,
                        None,
                    );
                    self.record_guarded_caller(
                        statement,
                        function.span,
                        function.id.as_ref().and_then(|id| id.symbol_id.get()),
                    );
                }
                Statement::VariableDeclaration(declaration)
                    if declaration.declarations.len() == 1 =>
                {
                    let declarator = &declaration.declarations[0];
                    if let BindingPattern::BindingIdentifier(id) = &declarator.id {
                        if declaration.kind == VariableDeclarationKind::Const
                            && declarator.type_annotation.is_none()
                            && let Some(Expression::Identifier(original)) = &declarator.init
                            && let (Some(symbol), Some(init)) =
                                (id.symbol_id.get(), original.reference_id.get())
                        {
                            self.copies.push(Copy {
                                symbol,
                                init,
                                statement: declaration.span,
                            });
                        }
                        match &declarator.init {
                            Some(Expression::ArrowFunctionExpression(arrow)) => {
                                self.consider(
                                    id.symbol_id.get(),
                                    declaration.span,
                                    arrow.span,
                                    arrow.scope_id.get(),
                                    false,
                                    Some((
                                        (**id).unstable_address(),
                                        declarator.type_annotation.is_some(),
                                    )),
                                );
                                self.record_guarded_caller(
                                    statement,
                                    arrow.span,
                                    id.symbol_id.get(),
                                );
                            }
                            Some(Expression::FunctionExpression(function))
                                if function.body.is_some() =>
                            {
                                self.consider(
                                    id.symbol_id.get(),
                                    declaration.span,
                                    function.span,
                                    function.scope_id.get(),
                                    false,
                                    Some((
                                        (**id).unstable_address(),
                                        declarator.type_annotation.is_some(),
                                    )),
                                );
                                self.record_guarded_caller(
                                    statement,
                                    function.span,
                                    id.symbol_id.get(),
                                );
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        let list = self.order.enter_list();
        for (ordinal, statement) in statements.iter().enumerate() {
            self.order
                .enter_statement(list, ordinal, statement.span().start);
            let entry = self.order.current().and_then(|position| {
                initialized_declaration(statement).map(|declaration| match declaration {
                    DeclarationEntry::Direct(declaration) => (
                        declaration.span,
                        lift_plan::Initialization::Statement(position),
                    ),
                    DeclarationEntry::Entry(declaration) => {
                        (declaration.span, lift_plan::Initialization::Entry(position))
                    }
                })
            });
            let outer = std::mem::replace(&mut self.declaration_entry, entry);
            self.visit_statement(statement);
            self.declaration_entry = outer;
        }
        self.order.exit_list(list);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_syntax::scope::ScopeFlags) {
        self.record_held_body(function.span, function.scope_id.get());
        if (function.r#async || function.generator)
            && let Some(scope) = function.scope_id.get()
        {
            self.deferred_execution.insert(scope);
        }
        if function.r#type == FunctionType::FunctionDeclaration
            && let Some(symbol) = function.id.as_ref().and_then(|id| id.symbol_id.get())
            && self.scoping.symbol_scope_id(symbol) != self.scoping.root_scope_id()
        {
            self.functionish.insert(symbol);
        }
        let skipped = u32::from(self.generators_left && function.generator);
        self.in_generator += skipped;
        let outer = std::mem::replace(&mut self.execution, function.scope_id.get());
        let initializing = self.initializing.take();
        walk::walk_function(self, function, flags);
        self.initializing = initializing;
        self.execution = outer;
        self.in_generator -= skipped;
    }

    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.record_held_body(arrow.span, arrow.scope_id.get());
        if arrow.r#async
            && let Some(scope) = arrow.scope_id.get()
        {
            self.deferred_execution.insert(scope);
        }
        let outer = std::mem::replace(&mut self.execution, arrow.scope_id.get());
        let initializing = self.initializing.take();
        walk::walk_arrow_function_expression(self, arrow);
        self.initializing = initializing;
        self.execution = outer;
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        let outer = self.execution.take();
        let initializing = self.initializing.take();
        walk::walk_class(self, class);
        self.initializing = initializing;
        self.execution = outer;
    }

    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if !self
            .checked
            .references
            .initialized_local_enum_references
            .is_empty()
        {
            self.literals.collect(
                declaration,
                self.scoping,
                &self.checked.function_tags.literal_constants,
                self.allocator,
            );
        }
        if let Some(&scope) = self.scopes.last() {
            for variable in &declaration.declarations {
                if let Some(binding) =
                    LexicalDeclaration::of_variable(variable, declaration.kind, scope, self.scoping)
                {
                    self.exact_bindings.insert(binding.symbol);
                }
            }
        }
        let position = self
            .declaration_entry
            .filter(|(span, _)| *span == declaration.span)
            .map(|(_, initialization)| initialization);
        let outer = std::mem::replace(&mut self.initializing, position);
        walk::walk_variable_declaration(self, declaration);
        self.initializing = outer;
    }

    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        let initializing = self.initializing;
        if let Some(lift_plan::Initialization::Statement(position)) = initializing
            && generated_initialized_copy(declarator, self.scoping, self.checked)
        {
            self.initializing = Some(lift_plan::Initialization::GeneratedStatement(position));
        }
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(init) = &declarator.init
            && let init_span = init.span()
            && matches!(
                init,
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
            )
            && !InstanceSpan::from_oxc(init_span).is_some_and(|site| self.values.contains(&site))
            && let Some(symbol) = id.symbol_id.get()
            && self.scoping.symbol_scope_id(symbol) != self.scoping.root_scope_id()
        {
            self.functionish.insert(symbol);
        }
        let outer = self.initialized_at.replace(declarator.span.end);
        walk::walk_variable_declarator(self, declarator);
        self.initialized_at = outer;
        self.initializing = initializing;
    }

    fn visit_formal_parameter(&mut self, parameter: &FormalParameter<'a>) {
        if let Some(&scope) = self.scopes.last()
            && let Some(binding) = LexicalDeclaration::of_parameter(parameter, scope, self.scoping)
        {
            self.exact_bindings.insert(binding.symbol);
        }
        let outer = self.initialized_at.replace(parameter.span.end);
        let initialization = self
            .initializing
            .replace(lift_plan::Initialization::Parameter);
        walk::walk_formal_parameter(self, parameter);
        self.initializing = initialization;
        self.initialized_at = outer;
    }

    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        if let Some(symbol) = identifier.symbol_id.get() {
            nominal_homes::record_root_binding(self, symbol, identifier);
            if CaptureOrigins::source_binding(
                identifier,
                symbol,
                self.exact_bindings.contains(&symbol),
                self.checked,
                self.scoping,
                &self.source_declarations.scalar,
                &self.source_declarations.tagged_cells,
            ) {
                self.binding_addresses
                    .entry(identifier.span.start)
                    .and_modify(|old| *old = None)
                    .or_insert(Some(identifier.unstable_address()));
            }
            let prior = self
                .bindings
                .insert(identifier.span.start, (symbol, identifier.name.to_string()));
            if prior.is_some() {
                self.repeated_bindings.insert(identifier.span.start);
            }
            if prior.is_some()
                && self
                    .checked
                    .locals
                    .generated_initialized_copies
                    .contains_key(&CheckedSite::of_oxc_binding(identifier))
            {
                self.ambiguous_generated.insert(identifier.span.start);
            }
            if let Some(end) = self.initialized_at {
                self.declared_end.insert(symbol, end);
                if let Some(initialization) = self.initializing {
                    self.initialization.insert(symbol, initialization);
                }
            }
        }
    }

    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        self.type_queries.record(query, self.checked, self.scoping);
        walk::walk_ts_type_query(self, query);
    }

    fn visit_ts_type_alias_declaration(&mut self, declaration: &TSTypeAliasDeclaration<'a>) {
        nominal_homes::record_alias(self, declaration);
        walk::walk_ts_type_alias_declaration(self, declaration);
    }

    fn visit_ts_interface_declaration(&mut self, declaration: &TSInterfaceDeclaration<'a>) {
        nominal_homes::record_interface(self, declaration);
        walk::walk_ts_interface_declaration(self, declaration);
    }

    fn visit_ts_enum_declaration(&mut self, declaration: &TSEnumDeclaration<'a>) {
        if let Some(symbol) = declaration.id.symbol_id.get() {
            let scope = self.scoping.symbol_scope_id(symbol);
            if let Some(position) = self.order.at_statement(declaration.span.start)
                && let Some(identity) = self
                    .checked
                    .erased
                    .enum_declarations
                    .get(&CheckedSite::of_oxc_binding(&declaration.id))
                && self
                    .checked
                    .erased
                    .enum_declarations
                    .get(&CheckedSite::of_oxc_ident_span(
                        self.scoping.symbol_span(symbol),
                    ))
                    == Some(identity)
                && self.execution
                    == Some(
                        typeudon_frontend_registration::statement_order::execution_scope(
                            self.scoping,
                            scope,
                        ),
                    )
                && self.scopes.last() == Some(&scope)
            {
                self.enum_fragments
                    .entry(symbol)
                    .or_default()
                    .push(lift_plan::EnumFragment {
                        span: declaration.span,
                        position,
                    });
            } else {
                self.invalid_fragments.insert(symbol);
            }
        }
        walk::walk_ts_enum_declaration(self, declaration);
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if let Expression::StaticMemberExpression(member) = expression
            && let Some(&scope) = self.scopes.last()
            && let Some(proof) =
                super::enums::erased_static_read(self.checked, self.scoping, member)
        {
            let reference = proof.reference();
            if !self.ambiguous_erased.contains(&reference)
                && self
                    .erased_reads
                    .insert(reference, (scope, super::enums::DirectRead::Static(proof)))
                    .is_some()
            {
                // A semantic reference must identify one occurrence, never a duplicated AST.
                self.erased_reads.remove(&reference);
                self.ambiguous_erased.insert(reference);
            }
        }
        if let Expression::StaticMemberExpression(member) = expression
            && let Some(execution) = self.execution
            && let Some(proof) =
                super::enums::deferred_static_read(self.checked, self.scoping, member)
        {
            let reference = proof.reference();
            if !self.ambiguous_erased.contains(&reference)
                && self
                    .deferred_reads
                    .insert(reference, (execution, proof))
                    .is_some()
            {
                self.deferred_reads.remove(&reference);
                self.ambiguous_erased.insert(reference);
            }
        }
        if let Expression::ComputedMemberExpression(member) = expression
            && let Some(&scope) = self.scopes.last()
            && let Some(execution) = self.execution
            && let Some(proof) =
                super::enums::ReverseRead::new(self.checked, self.scoping, execution, member)
        {
            let reference = proof.reference();
            if !self.ambiguous_erased.contains(&reference)
                && self
                    .reverse_reads
                    .insert(reference, (scope, proof))
                    .is_some()
            {
                self.reverse_reads.remove(&reference);
                self.ambiguous_erased.insert(reference);
            }
        }
        walk::walk_expression(self, expression);
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        nominal_homes::record_type_home_reference(self, identifier);
        if let Some((identity, reference, symbol)) =
            super::enums::local_identifier_identity(self.checked, self.scoping, identifier)
            && !self.ambiguous_erased.contains(&reference)
            && self
                .enum_references
                .insert(
                    reference,
                    nominal_homes::TypeReferenceReceipt {
                        identity,
                        symbol,
                        span: identifier.span,
                    },
                )
                .is_some()
        {
            self.enum_references.remove(&reference);
            self.ambiguous_erased.insert(reference);
        }
        if let Some(reference) = identifier.reference_id.get()
            && let Some(symbol) = self.scoping.get_reference(reference).symbol_id()
        {
            self.reads.push(lift_plan::Read {
                at: identifier.span.start,
                symbol,
                reference,
            });
            if !self.checked.function_tags.late_held_cells.is_empty()
                && self.checked.function_tags.late_held_cells.contains_key(
                    &InstancePosition::from_oxc(self.scoping.symbol_span(symbol).start),
                )
                && self.scoping.get_reference(reference).flags().is_value()
                && let Some(&scope) = self.scopes.last()
                && super::lexical_identity::resolved_symbol(
                    identifier,
                    reference,
                    scope,
                    self.scoping,
                ) == Some(Some(symbol))
            {
                self.late_accesses.entry(symbol).or_default().push(Site {
                    callee: identifier.span,
                    reference: Some(reference),
                    scope,
                    execution: self.execution,
                    position: self.order.current(),
                });
            }
        }
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let site = Site {
            callee: call.callee.span(),
            reference: None,
            scope: *self.scopes.last().expect("a call is inside a scope"),
            execution: self.execution,
            position: self.order.current(),
        };
        if let Some(span) = InstanceSpan::from_oxc(call.span)
            && self.record_entry_spans.contains(&span)
        {
            let actual = InstanceSpan::from_oxc(call.callee.span()).map(|callee| (callee, site));
            self.record_calls
                .entry(span)
                .and_modify(|known| *known = None)
                .or_insert(actual);
        }
        let immediate = super::iife::invoked_arrow_call(call)
            .and_then(|arrow| arrow.scope_id.get())
            .or_else(|| {
                super::callback_order::synchronous_array_callback_scope(call, self.checked)
            });
        if let Some(scope) = immediate
            && scope != site.scope
            && self
                .scoping
                .scope_ancestors(scope)
                .any(|ancestor| ancestor == site.scope)
        {
            self.immediate.insert(scope, site);
        }
        if !call.optional
            && let Expression::Identifier(identifier) = &call.callee
            && let Some(reference) = identifier.reference_id.get()
            && let Some(symbol) = self.scoping.get_reference(reference).symbol_id()
        {
            if resolved_direct_call(call, reference, site.scope, self.scoping).is_some() {
                self.exact_calls.insert(reference);
            }
            self.callee_references.insert(reference);
            self.sites.entry(symbol).or_default().push(Site {
                callee: identifier.span,
                reference: Some(reference),
                ..site
            });
        }
        walk::walk_call_expression(self, call);
    }
}

impl Finder<'_, '_> {
    /// Circular inference belongs to the actual checked direct call graph,
    /// not the function's spelling or a recursive-looking expression.
    fn recursive_symbols(&self) -> HashSet<SymbolId> {
        self.candidates
            .iter()
            .filter(|candidate| {
                self.sites.get(&candidate.symbol).is_some_and(|sites| {
                    sites.iter().any(|site| {
                        site.execution == Some(candidate.scope)
                            && site
                                .reference
                                .is_some_and(|reference| self.exact_calls.contains(&reference))
                    })
                })
            })
            .map(|candidate| candidate.symbol)
            .collect()
    }

    /// The copies that are only called, each with the candidate it names. Their calls are recorded
    /// as calls of that candidate, and stay recorded as their own: the plan proves that each copy
    /// is initialized at every invocation through its name, as it does for the candidate.
    fn accept_copies(&mut self) -> HashMap<SymbolId, SymbolId> {
        let scoping = self.scoping;
        let candidates: HashSet<SymbolId> = self
            .candidates
            .iter()
            .map(|candidate| candidate.symbol)
            .collect();
        let mut roots: HashMap<SymbolId, SymbolId> = HashMap::default();
        for copy in &self.copies {
            if let Some(original) = scoping.get_reference(copy.init).symbol_id()
                && let Some(root) = roots
                    .get(&original)
                    .copied()
                    .or_else(|| candidates.contains(&original).then_some(original))
            {
                roots.insert(copy.symbol, root);
            }
        }
        let hoisted: HashSet<_> = self
            .candidates
            .iter()
            .filter(|candidate| candidate.hoisted)
            .map(|candidate| candidate.symbol)
            .collect();
        let position = |symbol| match self.initialization.get(&symbol) {
            Some(lift_plan::Initialization::Statement(position)) => Some(*position),
            _ => None,
        };
        let function = |scope: ScopeId| {
            scoping
                .scope_ancestors(scope)
                .find(|&scope| scoping.scope_flags(scope).is_var())
        };
        // A copy of a copy that is kept reads it as a value, so the set shrinks until stable.
        let mut accepted: std::vec::Vec<&Copy> = self
            .copies
            .iter()
            .filter(|copy| roots.contains_key(&copy.symbol))
            .collect();
        loop {
            let inits: HashSet<ReferenceId> = accepted.iter().map(|copy| copy.init).collect();
            let symbols: HashSet<SymbolId> = accepted.iter().map(|copy| copy.symbol).collect();
            let before = accepted.len();
            accepted.retain(|copy| {
                let original = scoping.get_reference(copy.init).symbol_id();
                original.is_some_and(|original| {
                    (candidates.contains(&original) || symbols.contains(&original))
                        && (hoisted.contains(&original)
                            || position(original).is_some_and(|before| {
                                self.order.precedes(before, position(copy.symbol))
                            }))
                }) && scoping
                    .get_resolved_reference_ids(copy.symbol)
                    .iter()
                    .all(|reference| {
                        self.callee_references.contains(reference)
                            || inits.contains(reference)
                                && function(scoping.get_reference(*reference).scope_id())
                                    == function(scoping.symbol_scope_id(copy.symbol))
                    })
            });
            if accepted.len() == before {
                break;
            }
        }
        let accepted: std::vec::Vec<(SymbolId, ReferenceId)> = accepted
            .iter()
            .map(|copy| (copy.symbol, copy.init))
            .collect();
        let mut found = HashMap::default();
        for (symbol, init) in accepted {
            let root = roots[&symbol];
            // The initializer reads the function without being a use of it as a value.
            self.callee_references.insert(init);
            let sites = self.sites.get(&symbol).cloned().unwrap_or_default();
            self.sites.entry(root).or_default().extend(sites);
            self.names.entry(root).or_default().push(symbol);
            found.insert(symbol, root);
        }
        found
    }
}

/// The variables a lifted function takes, by name and type, in the order its calls pass them.
type Captures = std::vec::Vec<(String, ClosureCapture)>;
/// The actual checked annotation ASTs, in the corresponding planned capture order.
type CaptureAnnotations<'a> = std::vec::Vec<Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>>;
type PrefixProjections<'a> = HashMap<SymbolId, CaptureAnnotations<'a>>;

/// A function that is lifted: its name at the module, what each call passes, and its signature.
struct Lift<'a> {
    symbol: SymbolId,
    parameters: std::vec::Vec<String>,
    name: String,
    captures: Captures,
    capture_annotations: Option<CaptureAnnotations<'a>>,
    observations: std::vec::Vec<usize>,
    signature: MethodSignature,
    written_return: Option<crate::check::type_projection::WrittenReturn>,
    /// The offset of the name in the text that declares the module function.
    start: u32,
    /// Where the declaration was, the start of the read of each capture that is followed.
    capture_entries: std::vec::Vec<crate::hir::CaptureEntry>,
    guarded_presence: bool,
    checked_transport: bool,
}

impl Lift<'_> {
    /// An actual selected direct lift preserving its authored argument
    /// sequence needs the ordinary call receipt even without capture slots.
    /// A generated capture or observation prefix still has its own proof.
    fn has_only_source_arguments(&self) -> bool {
        !self.signature.parameters.is_empty()
            && self.captures.is_empty()
            && self.observations.is_empty()
    }
}

/// A function taken out of its declaration.
struct Moved<'a> {
    lift: usize,
    params: oxc_allocator::Box<'a, FormalParameters<'a>>,
    return_type: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    body: oxc_allocator::Box<'a, FunctionBody<'a>>,
    is_async: bool,
}

type Position = typeudon_frontend_registration::site::InstancePosition;
type Forwarding = HashMap<(SymbolId, Position), (SymbolId, lift_plan::ForwardedCapture)>;
#[derive(Default)]
struct ProjectionComponents {
    slots: HashMap<(SymbolId, Position), SymbolId>,
    guarded: HashSet<(SymbolId, Position)>,
    transport: HashMap<(SymbolId, Position), HashSet<SymbolId>>,
}

impl ProjectionComponents {
    /// A source domain can nominate its complete invocation transport only
    /// when every checked destination component survived actual promotion.
    fn checked_transports(
        &self,
        promoted_captures: &HashSet<(SymbolId, Position)>,
    ) -> HashSet<(SymbolId, Position)> {
        let promoted_components: HashSet<_> = promoted_captures
            .iter()
            .filter_map(|slot| self.slots.get(slot).map(|&component| (slot.1, component)))
            .collect();
        let transport_components: HashSet<_> = self
            .transport
            .iter()
            .filter(|(slot, targets)| {
                !targets.is_empty()
                    && targets
                        .iter()
                        .all(|target| promoted_components.contains(&(slot.1, *target)))
            })
            .map(|(&slot, _)| slot)
            .collect();
        self.slots
            .iter()
            .filter_map(|(&slot, &component)| {
                transport_components
                    .contains(&(component, slot.1))
                    .then_some(slot)
            })
            .collect()
    }
}

struct Lifts<'a> {
    source: &'a str,
    /// As `Finder::generators_left`, and how many such generators the traversal is inside.
    generators_left: bool,
    in_generator: u32,
    plans: HashMap<SymbolId, usize>,
    forwarding: Forwarding,
    forwarded: HashMap<(ReferenceId, Position), String>,
    forwarded_reads: HashMap<ReferenceId, (SymbolId, String)>,
    lifts: std::vec::Vec<Lift<'a>>,
    statements: HashMap<u32, usize>,
    /// The starts of the declarations of the copies of lifted functions.
    removed: HashSet<u32>,
    moved: std::vec::Vec<Moved<'a>>,
    /// The offset of each callee that now names a module function, and which one.
    callees: std::vec::Vec<(u32, usize)>,
    /// The site and dependency reads of each variable a call passes, with whether
    /// the argument observes the value itself or transports its storage identity.
    arguments: std::vec::Vec<(
        CheckedSite<Ident>,
        std::vec::Vec<typeudon_frontend_registration::site::InstanceSpan>,
        crate::hir::ReadObservation,
    )>,
    binding_addresses: HashMap<u32, Option<Address>>,
    capture_arguments: std::vec::Vec<(Address, Address)>,
    direct_calls: std::vec::Vec<(Address, usize)>,
    promoted_captures: HashSet<(
        SymbolId,
        typeudon_frontend_registration::site::InstancePosition,
    )>,
    transport_captures: HashSet<(SymbolId, Position)>,
    /// The calls rewritten, which are no calls through a function value: a copy's name has one.
    calls: std::vec::Vec<SourceSpan>,
    erased_reads: HashMap<ReferenceId, super::enums::DirectRead>,
    nominal_homes: nominal_homes::Prepared<'a>,
    observations: observations::Prepared,
    erased_failure: Option<Span>,
    next: u32,
}

impl<'a> Lifts<'a> {
    fn finish_routes(&self) -> anyhow::Result<()> {
        typeudon_hir::ensure_supported!(
            self.forwarding.is_empty()
                && self.forwarded.is_empty()
                && self.forwarded_reads.is_empty(),
            "a local function's captured binding cannot be transported through its actual callers"
        );
        if let Some(span) = self
            .erased_failure
            .or_else(|| self.observations.pending_span())
            .or_else(|| {
                self.erased_reads
                    .values()
                    .map(|proof| proof.span())
                    .min_by_key(|span| span.start)
            })
        {
            return Err(typeudon_hir::Unsupported::reject_at(
                typeudon_hir::Origin {
                    start: span.start,
                    end: span.end,
                },
                "a local function enum read could not be materialized at its authenticated occurrence",
            ));
        }
        Ok(())
    }

    /// Register the exact generated parameter prefix and the authored signature before moving
    /// any body. The capture-narrowing and observed-value authorities remain separate.
    fn register(
        &mut self,
        candidate: &Candidate,
        function: &LocalFunction,
        captures: Captures,
        annotations: CaptureAnnotations<'a>,
        checked: &CheckedSource,
        recursive_return: bool,
    ) {
        let symbol = candidate.symbol;
        let index = self.lifts.len();
        self.plans.insert(symbol, index);
        self.statements.insert(candidate.statement.start, index);
        let mut parameters: std::vec::Vec<ParameterSignature> = captures
            .iter()
            .map(|(_, capture)| ParameterSignature {
                ty: capture.ty,
                stable_reference: false,
                never: false,
            })
            .collect();
        let observations = self.observations.take_parameters(symbol);
        parameters.extend(
            observations
                .iter()
                .map(|index| self.observations.parameter(*index)),
        );
        parameters.extend(function.signature.parameters.iter().cloned());
        self.lifts.push(Lift {
            symbol,
            parameters: std::vec::Vec::new(),
            name: String::new(),
            captures,
            capture_annotations: Some(annotations),
            observations,
            signature: MethodSignature {
                parameters,
                return_kind: function.signature.return_kind,
                never: function.signature.never,
            },
            written_return: recursive_return
                .then(|| function.written_return.clone())
                .flatten(),
            start: 0,
            capture_entries: std::vec::Vec::new(),
            guarded_presence: false,
            checked_transport: false,
        });
        // A hoisted declaration has no allocation at its written statement.
        // Only the actual retained all-entrance projection may propose an
        // invocation receipt for a full checked scalar domain.
        use crate::hir::CaptureEntry;
        let lift = self.lifts.last_mut().expect("the lift was just pushed");
        lift.capture_entries = lift
            .captures
            .iter()
            .map(|(_, capture)| {
                if candidate.hoisted {
                    if self
                        .promoted_captures
                        .contains(&(symbol, capture.declaration))
                        && capture
                            .printable
                            .as_ref()
                            .and_then(|projection| projection.full_scalar_domain())
                            == Some(capture.ty)
                    {
                        CaptureEntry::Invocation
                    } else {
                        CaptureEntry::Unfollowed
                    }
                } else if capture.followed(
                    typeudon_frontend_registration::site::InstancePosition::from_oxc(
                        candidate.statement.start,
                    ),
                    &checked.captured_narrowed_reads,
                ) {
                    CaptureEntry::Snapshot(0)
                } else {
                    CaptureEntry::Unfollowed
                }
            })
            .collect();
        lift.guarded_presence =
            lift.captures
                .iter()
                .zip(&lift.capture_entries)
                .any(|((_, capture), entry)| {
                    matches!(entry, CaptureEntry::Snapshot(_))
                        && self
                            .promoted_captures
                            .contains(&(symbol, capture.declaration))
                        && CaptureOrigins::guarded_presence(capture)
                });
        lift.checked_transport = lift.captures.iter().any(|(_, capture)| {
            !capture.cell
                && !capture.deferred
                && capture.ty.null
                && !capture.ty.undefined
                && capture.ty.ordinary_capture_payload()
                && self
                    .transport_captures
                    .contains(&(symbol, capture.declaration))
        });
    }
}

/// Which local functions a run lifts.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Select {
    /// Those that capture nothing. Why apart, and before the passes that write generators and
    /// comparisons: they read such a function as a function of the module.
    CaptureFree,
    /// Every other, once the cells of the captured variables are allocated.
    Rest,
}

/// The module function each rewritten call names, by the offset of its callee.
pub(super) type Calls = std::vec::Vec<(u32, u32)>;

fn select_type_queries(
    finder: &Finder<'_, '_>,
    plan: &[(SymbolId, std::vec::Vec<(String, ClosureCapture)>)],
    selected_homes: &HashSet<SymbolId>,
) -> anyhow::Result<HashMap<Span, lexical_queries::QueryProjection>> {
    let selected = plan
        .iter()
        .map(|(symbol, _)| *symbol)
        .collect::<HashSet<_>>();
    let scopes = finder
        .candidates
        .iter()
        .filter(|candidate| selected.contains(&candidate.symbol))
        .map(|candidate| candidate.scope)
        .collect();
    finder
        .type_queries
        .select(finder.scoping, &scopes, selected_homes)
}

fn held_values(checked: &CheckedSource) -> HashSet<InstanceSpan> {
    checked
        .function_tags
        .functions
        .keys()
        .filter_map(|span| InstanceSpan::from_oxc(Span::new(span.start, span.end)))
        .chain(checked.function_tags.closure_functions.keys().copied())
        .collect()
}

/// Consult the current call census before a rewrite can erase the original read.
/// Final parameter selection still runs on the rewritten tree.
pub(super) fn initialized_at_invocations<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    queries: &HashSet<(ScopeId, SymbolId)>,
) -> HashSet<(ScopeId, SymbolId)> {
    let facts = &checked.function_tags.local_functions;
    if queries.is_empty() || facts.is_empty() {
        return HashSet::default();
    }
    let mut finder = Finder::new(
        allocator,
        scoping,
        facts,
        checked,
        held_values(checked),
        SourceCaptureDeclarations::default(),
        Select::Rest,
    );
    finder.visit_program(program);
    finder.finish_record_entries();
    finder.accept_copies();
    let homes = nominal_homes::Homes::prove(&finder);
    let (census, _) = census(&finder, facts, Select::Rest, &homes);
    lift_plan::initialized_at_invocations(&census, queries)
}

/// Resolve every late mutable-cell placement on the current, still-unmoved
/// lexical tree. The same direct/held caller census proves all original reads
/// and writes, and the actual statement order selects the earliest owner.
pub(super) fn late_held_cell_placements<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> Option<HashMap<u32, u32>> {
    if checked.function_tags.late_held_cells.is_empty() {
        return Some(HashMap::default());
    }
    let facts = &checked.function_tags.local_functions;
    let mut finder = Finder::new(
        allocator,
        scoping,
        facts,
        checked,
        held_values(checked),
        SourceCaptureDeclarations::default(),
        Select::Rest,
    );
    finder.visit_program(program);
    finder.finish_record_entries();
    finder.accept_copies();
    let mut placements = HashMap::default();
    let mut accesses = HashMap::default();
    let declaration = |at| {
        let &(symbol, _) = finder.bindings.get(&at)?;
        if finder.repeated_bindings.contains(&at) || !finder.exact_bindings.contains(&symbol) {
            return None;
        }
        let lift_plan::Initialization::Statement(position) = *finder.initialization.get(&symbol)?
        else {
            return None;
        };
        Some((symbol, position))
    };
    for (binding, holders) in &checked.function_tags.late_held_cells {
        if binding.instance != 0 {
            return None;
        }
        let at = binding.oxc_offset();
        let (symbol, init) = declaration(at)?;
        let mut earliest = None;
        for holder in holders {
            if holder.instance != 0 {
                return None;
            }
            let offset = holder.oxc_offset();
            let (held, position) = declaration(offset)?;
            if scoping.symbol_scope_id(held) != scoping.symbol_scope_id(symbol)
                || !finder.order.precedes(position, Some(init))
            {
                return None;
            }
            if earliest.is_none_or(|(_, prior)| finder.order.precedes(position, Some(prior))) {
                earliest = Some((offset, position));
            }
        }
        let (holder, _) = earliest?;
        placements.insert(at, holder);
        let sites = finder.late_accesses.get(&symbol)?.clone();
        let actual: HashSet<_> = scoping
            .get_resolved_reference_ids(symbol)
            .iter()
            .copied()
            .filter(|id| scoping.get_reference(*id).flags().is_value())
            .collect();
        let recorded: HashSet<_> = sites.iter().filter_map(|site| site.reference).collect();
        if recorded != actual || recorded.len() != sites.len() {
            return None;
        }
        accesses.insert(symbol, sites);
    }
    let homes = nominal_homes::Homes::prove(&finder);
    let (census, _) = census(&finder, facts, Select::Rest, &homes);
    lift_plan::initialized_accesses(&census, &accesses).then_some(placements)
}

fn remove_rewritten_calls(checked: &mut CheckedSource, calls: std::vec::Vec<SourceSpan>) {
    for call in calls {
        checked.function_tags.calls.remove(&call);
        if let Some(site) = InstanceSpan::from_oxc(Span::new(call.start, call.end)) {
            checked.function_tags.closure_calls.remove(&site);
        }
    }
}

pub(super) struct CaptureInputs<'s, 'a> {
    pub source: Option<&'s super::ordinary_scalar_reads::SourceReads<'a>>,
    pub cells: Option<&'s super::closure_cells::EntryTypes<'a>>,
}

impl CaptureInputs<'_, '_> {
    fn declarations(&self) -> SourceCaptureDeclarations {
        SourceCaptureDeclarations {
            scalar: self
                .source
                .map(|source| source.captured_declarations())
                .unwrap_or_default(),
            tagged_cells: self
                .cells
                .map(|cells| cells.tagged_cell_bindings())
                .unwrap_or_default(),
        }
    }
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    select: Select,
    captures: CaptureInputs<'_, 'a>,
) -> anyhow::Result<(Scoping, Calls)> {
    let mut facts: HashMap<InstanceSpan, LocalFunction> = match select {
        Select::CaptureFree => checked
            .function_tags
            .local_functions
            .iter()
            .map(|(span, function)| (*span, function.clone()))
            .collect(),
        Select::Rest => std::mem::take(&mut checked.function_tags.local_functions),
    };
    record_required_late_lifts(checked, &facts, select);
    if facts.is_empty() {
        return Ok((scoping, Calls::new()));
    }
    // Why built again: the passes before this one write names and scopes the scoping handed over
    // does not know (the constructor of a class written as a function), and whether a call can
    // name a variable is a question about the names the program has.
    let scoping = {
        drop(scoping);
        oxc_semantic::SemanticBuilder::new()
            .build(program)
            .semantic
            .into_scoping()
    };
    if select == Select::Rest {
        capture_projection::retain_direct_entries(
            allocator, program, &scoping, checked, &mut facts,
        );
    }
    let mut finder = Finder::new(
        allocator,
        &scoping,
        &facts,
        checked,
        held_values(checked),
        captures.declarations(),
        select,
    );
    finder.visit_program(program);
    finder.finish_record_entries();
    finder.complete_enum_inventory(program);
    finder.retain_ordered_enum_fragments();
    let copies = finder.accept_copies();
    let homes = nominal_homes::Homes::prove(&finder);
    let Some((
        mut plan,
        lexical_blocked,
        required_erased,
        required_deferred,
        routes,
        projection_routes,
        projection_components,
        strict_lifts,
        entry_projections,
        forwarding,
        mut selected_homes,
        relocated_lifts,
        recursive_return_symbols,
    )) = plan(&finder, &facts, select, &homes)?
    else {
        return Ok((scoping, Calls::new()));
    };
    let promoted_captures = capture_projection::promote(
        &mut plan,
        &finder,
        program,
        &projection_routes,
        &projection_components,
    );
    let transport_captures = projection_components.checked_transports(&promoted_captures);
    homes.include_dependencies(&mut selected_homes);
    let direct_queries = select_type_queries(&finder, &plan, &selected_homes)?;
    homes.validate_surface(&finder, &selected_homes, &relocated_lifts, &direct_queries)?;
    let nominal_homes = homes.select(&selected_homes, direct_queries)?;
    bindings.unlifted_lexical_bindings.extend(lexical_blocked);
    let cell_entries = captures
        .cells
        .map(|entries| entries.retained(program, &scoping, allocator));
    let mut prefixes = prepare_capture_prefixes(&plan, allocator);
    validate_generated_prefix(
        &prefixes,
        &routes,
        &strict_lifts,
        !selected_homes.is_empty(),
    )?;
    // A generated cell entry can name its actual class, but that is not an
    // ordinary source type projection for transporting an enum observation.
    add_cell_prefixes(&plan, &mut prefixes, cell_entries.as_ref(), allocator);
    require_late_direct_prefix(&prefixes, &entry_projections)?;
    let required = finder.take_required_enum_reads(required_erased, required_deferred)?;
    let Some(observations) = observations::Prepared::collect(&mut finder, routes) else {
        typeudon_hir::bail_unsupported!(
            "a local function enum observation cannot be represented at its authenticated calls"
        );
    };
    let Finder {
        candidates,
        copies: written,
        bindings: declared,
        binding_addresses,
        ..
    } = finder;
    let mut pass = Lifts {
        source: program.source_text,
        removed: HashSet::default(),
        calls: std::vec::Vec::new(),
        plans: HashMap::default(),
        forwarding,
        forwarded: HashMap::default(),
        forwarded_reads: HashMap::default(),
        lifts: std::vec::Vec::new(),
        statements: HashMap::default(),
        moved: std::vec::Vec::new(),
        callees: std::vec::Vec::new(),
        arguments: std::vec::Vec::new(),
        binding_addresses,
        capture_arguments: std::vec::Vec::new(),
        direct_calls: std::vec::Vec::new(),
        promoted_captures,
        transport_captures,
        erased_reads: required,
        nominal_homes,
        observations,
        erased_failure: None,
        next: checked.view_facts.next_synthetic,
        generators_left: select == Select::Rest,
        in_generator: 0,
    };
    for (symbol, captures) in plan {
        let candidate = candidates
            .iter()
            .find(|candidate| candidate.symbol == symbol)
            .expect("a plan is made for a candidate");
        let function = &facts[&candidate.key];
        let Some(annotations) = prefixes.remove(&symbol) else {
            typeudon_hir::bail_unsupported!(
                "a planned capture prefix has no exact materialization receipt"
            );
        };
        pass.register(
            candidate,
            function,
            captures,
            annotations,
            checked,
            recursive_return_symbols.contains(&symbol),
        );
    }
    if !pass.observations.parameters_complete() {
        typeudon_hir::bail_unsupported!(
            "a local function enum observation has no authenticated lifted parameter"
        );
    }
    // The copies of a lifted function are gone: their calls name the module function.
    for copy in &written {
        if let Some(root) = copies.get(&copy.symbol)
            && let Some(&lift) = pass.plans.get(root)
        {
            pass.plans.insert(copy.symbol, lift);
            pass.removed.insert(copy.statement.start);
        }
    }
    if select == Select::CaptureFree {
        // A function lifted here is no variable the ones lifted later capture: their calls
        // name the module function.
        let gone: HashSet<u32> = declared
            .iter()
            .filter(|(_, (symbol, _))| pass.plans.contains_key(symbol))
            .map(|(offset, _)| *offset)
            .collect();
        for function in checked.function_tags.local_functions.values_mut() {
            function
                .captures
                .retain(|capture| !gone.contains(&capture.declaration.oxc_offset()));
        }
    }
    traverse_mut(&mut pass, allocator, program, scoping, ());
    pass.finish_routes()?;
    let Lifts {
        mut lifts,
        mut moved,
        callees,
        arguments,
        binding_addresses,
        capture_arguments,
        direct_calls,
        observations,
        nominal_homes,
        calls: rewritten,
        next,
        ..
    } = pass;
    remove_rewritten_calls(checked, rewritten);
    for (site, read, observation) in arguments {
        checked.copy_read_facts(&read, site, observation);
    }
    let base = next;
    let mut text = " ".repeat(base as usize);
    for lift in &mut lifts {
        text.push_str("function ");
        lift.start = u32::try_from(text.len()).expect("the text is within u32");
        text.push_str(&lift.name);
        text.push('(');
        let mut parameters = lift.parameters.clone();
        parameters.extend(
            lift.observations
                .iter()
                .map(|index| observations.header(*index)),
        );
        text.push_str(&parameters.join(", "));
        text.push_str(") {}\n");
    }
    let text: &'a str = allocator.alloc_str(&text);
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    let (mut statements, rebound_homes, qualified_homes) = nominal_homes.finish()?;
    let mut parsed = parsed.program.body.into_iter();
    moved.sort_by_key(|moved| moved.lift);
    for moved in moved {
        let Some(Statement::FunctionDeclaration(mut function)) = parsed.next() else {
            unreachable!("a function was written for each lift")
        };
        materialize_capture_prefix(
            &mut function,
            &mut lifts[moved.lift],
            checked,
            &binding_addresses,
            bindings,
        )?;
        let params = moved.params.unbox();
        function.params.items.extend(params.items);
        function.params.rest = params.rest;
        function.return_type = moved.return_type;
        function.body = Some(moved.body);
        function.r#async = moved.is_async;
        bindings.output_direct_lifts.record_moved(
            &function,
            lifts[moved.lift].start,
            &checked.references.static_this_receivers,
            &checked.private_lexical,
        );
        statements.push(Statement::FunctionDeclaration(function));
        bindings.synthesized_functions.insert(
            SourceOffset(lifts[moved.lift].start),
            lifts[moved.lift].signature.clone(),
        );
    }
    if lifts.iter().any(|lift| lift.capture_annotations.is_some()) {
        typeudon_hir::bail_unsupported!("a planned capture prefix was not materialized");
    }
    checked.view_facts.next_synthetic = base + u32::try_from(text.len()).unwrap_or(0) + 1;
    let at = program
        .body
        .iter()
        .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
        .count();
    program.body.splice(at..at, statements);
    // The functions were moved and the calls are new: no scope owns them.
    let scoping = oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping();
    rebound_homes.verify(program, &scoping)?;
    bindings.output_nominal_homes.extend(qualified_homes);
    for (address, declaration) in capture_arguments {
        bindings
            .capture_origins
            .record_argument(address, declaration);
    }
    for (address, lift) in direct_calls {
        bindings
            .capture_origins
            .record_call(address, FunctionId(lifts[lift].start));
    }
    let calls: Calls = callees
        .iter()
        .map(|(offset, lift)| (*offset, lifts[*lift].start))
        .collect();
    bindings
        .output_direct_lifts
        .calls
        .extend(calls.iter().copied());
    Ok((scoping, calls))
}

/// Retain real snapshot allocations and selected direct invocation proposals
/// separately, at the emitted function declaration's actual identity.
fn record_capture_entries(
    lift: &mut Lift<'_>,
    checked: &mut CheckedSource,
    origins: &mut CaptureOrigins,
) {
    let entries = std::mem::take(&mut lift.capture_entries);
    if lift.has_only_source_arguments()
        || lift.guarded_presence
        || lift.checked_transport
        || entries.contains(&crate::hir::CaptureEntry::Invocation)
    {
        // A source-only selected lift preserves its actual argument sequence;
        // capture prefixes require their existing retained projection receipt.
        // Record the emitted target independently of constant leaves.
        origins.record_function(FunctionId(lift.start));
    }
    for entry in &entries {
        if let crate::hir::CaptureEntry::Snapshot(at) = entry {
            checked.capture_creations.insert(SourceSpan {
                start: *at,
                end: *at,
            });
        }
    }
    checked.capture_parameters.insert(lift.start, entries);
}

/// Materialize and register all receipts belonging to the actual checked
/// capture prefix before adding the authored parameters and moving its body.
fn materialize_capture_prefix<'a>(
    function: &mut Function<'a>,
    lift: &mut Lift<'a>,
    checked: &mut CheckedSource,
    binding_addresses: &HashMap<u32, Option<Address>>,
    bindings: &mut Bindings,
) -> anyhow::Result<()> {
    record_capture_entries(lift, checked, &mut bindings.capture_origins);
    consume_capture_prefix(function, lift)?;
    bindings.callable_direct_entries.record(
        function,
        SourceOffset(lift.start),
        lift.captures.iter().map(|(_, capture)| capture),
        &lift.signature,
    );
    record_capture_parameter_origins(
        function,
        lift,
        binding_addresses,
        &mut bindings.capture_origins,
    );
    Ok(())
}

fn record_capture_parameter_origins(
    function: &Function<'_>,
    lift: &Lift<'_>,
    binding_addresses: &HashMap<u32, Option<Address>>,
    origins: &mut CaptureOrigins,
) {
    for (ordinal, (parameter, (_, capture))) in
        function.params.items.iter().zip(&lift.captures).enumerate()
    {
        if CaptureOrigins::retained_binding(capture)
            && let Some(Some(&declaration)) = binding_addresses
                .get(&capture.declaration.oxc_offset())
                .map(|a| a.as_ref())
            && let BindingPattern::BindingIdentifier(binding) = &parameter.pattern
        {
            origins.record_parameter(
                binding.unstable_address(),
                ParameterOrigin {
                    declaration,
                    function: FunctionId(lift.start),
                    ordinal,
                },
            );
        }
    }
}

fn record_required_late_lifts(
    checked: &mut CheckedSource,
    facts: &HashMap<InstanceSpan, LocalFunction>,
    select: Select,
) {
    if select == Select::Rest {
        // This uses the actual current fact keys, including copied instances.
        // A late direct cell is only legal if every invocation is proved and
        // the local value representation is completely eliminated.
        checked.function_tags.required_local_lifts.extend(
            facts
                .iter()
                .filter(|(_, function)| function.requires_lift)
                .map(|(span, _)| *span),
        );
    }
}

/// Check the same actual minted capture prefix that emission will consume,
/// including selected callers which forward an authenticated late binding.
fn require_late_direct_prefix(
    prefixes: &PrefixProjections<'_>,
    required: &lift_plan::EntryProjections,
) -> anyhow::Result<()> {
    typeudon_hir::ensure_supported!(
        observations::ordinary_parameters_projected(prefixes, &[], &required.late_cells),
        "a late direct cell requires checked projection of its generated capture parameters"
    );
    typeudon_hir::ensure_supported!(
        observations::ordinary_parameters_projected(prefixes, &[], &required.transitive),
        "a transitive local function requires checked projection of its generated capture parameters"
    );
    typeudon_hir::ensure_supported!(
        observations::ordinary_parameters_projected(prefixes, &[], &required.distinct_components),
        "a distinct local capture component requires checked projection of its generated capture parameters"
    );
    Ok(())
}

fn validate_generated_prefix(
    prefixes: &PrefixProjections<'_>,
    routes: &[lift_plan::ObservationRoute],
    strict_lifts: &HashSet<SymbolId>,
    has_selected_homes: bool,
) -> anyhow::Result<()> {
    // A varying observation or transported type requires every ordinary capture
    // parameter in its actual selected route to have a materializable checked annotation.
    if !observations::ordinary_parameters_projected(prefixes, routes, &HashSet::default()) {
        typeudon_hir::bail_unsupported!(
            "a varying local function enum observation requires checked projection of the other generated capture parameters"
        );
    }
    if !observations::ordinary_parameters_projected(prefixes, &[], strict_lifts) {
        if has_selected_homes {
            typeudon_hir::bail_unsupported!(
                "a direct nominal enum home requires checked projection of the other generated capture parameters"
            );
        }
        typeudon_hir::bail_unsupported!(
            "a direct enum reverse lookup requires checked projection of the other generated capture parameters"
        );
    }
    Ok(())
}

/// Records the call of each module function the lifting wrote, once the passes that rebuild the
/// scoping have run: a reference is known by its callee's offset until then.
pub(super) fn record_calls<'a>(program: &Program<'a>, calls: &Calls, bindings: &mut Bindings) {
    if calls.is_empty() {
        return;
    }
    let mut reads = Reads {
        callees: calls.iter().copied().collect(),
        found: std::vec::Vec::new(),
    };
    reads.visit_program(program);
    for (reference, function) in reads.found {
        bindings
            .function_reads
            .insert(reference, FunctionId(function));
    }
}

/// Mint the actual shared exact source annotation once for each planned ordinary capture.
fn prepare_capture_prefixes<'a>(
    plan: &[(SymbolId, Captures)],
    allocator: &'a Allocator,
) -> PrefixProjections<'a> {
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    plan.iter()
        .map(|(symbol, captures)| {
            let annotations = captures
                .iter()
                .map(|(_, capture)| {
                    super::synthesized_functions::exact_annotation(
                        capture.printable.as_ref()?,
                        capture.ty,
                        &builder,
                    )
                })
                .collect();
            (*symbol, annotations)
        })
        .collect()
}

/// Supplement the existing source prefix with actual generated private cell
/// class identities at ordinary local entry positions. The transport proof
/// above has already been checked and is never inferred from a cell carrier.
fn add_cell_prefixes<'a>(
    plan: &[(SymbolId, Captures)],
    prefixes: &mut PrefixProjections<'a>,
    cells: Option<&super::closure_cells::RetainedEntryTypes>,
    allocator: &'a Allocator,
) {
    let Some(cells) = cells else {
        return;
    };
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    for (symbol, captures) in plan {
        let Some(prefix) = prefixes.get_mut(symbol) else {
            continue;
        };
        for ((_, capture), annotation) in captures.iter().zip(prefix) {
            if annotation.is_some() {
                continue;
            }
            if let Some(names) = cells.names(capture) {
                let parameter = ParameterSignature {
                    ty: capture.ty,
                    stable_reference: false,
                    never: false,
                };
                *annotation = super::synthesized_functions::capture_annotation(
                    capture,
                    &parameter,
                    &builder,
                    Some(names),
                );
            }
        }
    }
}

/// Consume the minted source/cell annotation receipts, not a second type
/// projection. Only the checked prefix changes; observation and authored
/// parameters keep their independent materialization.
fn consume_capture_prefix<'a>(
    function: &mut Function<'a>,
    lift: &mut Lift<'a>,
) -> anyhow::Result<()> {
    let Some(annotations) = lift.capture_annotations.take() else {
        typeudon_hir::bail_unsupported!("a planned capture prefix was already materialized");
    };
    if annotations.len() != lift.captures.len()
        || function.params.items.len() != lift.captures.len() + lift.observations.len()
        || function
            .params
            .items
            .iter()
            .skip(lift.captures.len())
            .any(|parameter| parameter.type_annotation.is_none())
    {
        typeudon_hir::bail_unsupported!(
            "a generated helper did not retain its checked capture prefix"
        );
    }
    for ((parameter, name), annotation) in function
        .params
        .items
        .iter_mut()
        .zip(&lift.parameters)
        .zip(annotations)
    {
        if !matches!(&parameter.pattern, BindingPattern::BindingIdentifier(binding) if binding.name.as_str() == name)
            || parameter.type_annotation.is_some()
            || parameter.optional
            || parameter.initializer.is_some()
        {
            typeudon_hir::bail_unsupported!(
                "a generated helper did not retain its checked capture prefix"
            );
        }
        parameter.type_annotation = annotation;
    }
    Ok(())
}

/// The captures of each function that is lifted, in the order its calls pass them: of the local
/// functions, those whose every read is a call, and whose captured variables each call can name
/// and finds initialized.
type LocalPlan = (
    std::vec::Vec<(SymbolId, Captures)>,
    std::vec::Vec<Address>,
    HashSet<ReferenceId>,
    HashMap<ReferenceId, usize>,
    std::vec::Vec<lift_plan::ObservationRoute>,
    HashMap<SymbolId, lift_plan::ProjectionRoute>,
    ProjectionComponents,
    HashSet<SymbolId>,
    lift_plan::EntryProjections,
    Forwarding,
    HashSet<SymbolId>,
    HashSet<SymbolId>,
    HashSet<SymbolId>,
);

/// The actual source declaration behind a distinct component, either an
/// exact direct initializer entry or a full declared body with independently
/// guarded crossings. Both use the same complete reader census below.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SourceEntry<'a> {
    Direct(&'a crate::check::type_projection::DirectEntry),
    Guarded {
        declaration: Position,
        declared: &'a crate::check::type_projection::PrintableType,
    },
}

impl<'a> SourceEntry<'a> {
    fn merge(self, other: Self) -> Option<Self> {
        if self == other {
            return Some(self);
        }
        match (self, other) {
            (
                Self::Direct(proof),
                Self::Guarded {
                    declaration,
                    declared,
                },
            )
            | (
                Self::Guarded {
                    declaration,
                    declared,
                },
                Self::Direct(proof),
            ) => (proof.declaration() == declaration && proof.declared() == declared)
                .then_some(Self::Direct(proof)),
            _ => None,
        }
    }

    fn accepts_reader(
        self,
        capture: &ClosureCapture,
        guard: Option<&crate::check::type_projection::NarrowedCapture>,
    ) -> bool {
        use crate::check::type_projection::PrintableType;
        if capture.cell || capture.deferred {
            return false;
        }
        match self {
            Self::Direct(proof) => {
                capture.declaration == proof.declaration()
                    && match &capture.printable {
                        Some(PrintableType::DirectEntry(other)) => other == proof,
                        Some(exact) => exact == proof.declared(),
                        None => guard.is_some_and(|guard| proof.accepts_guard_entry(guard)),
                    }
            }
            Self::Guarded {
                declaration,
                declared,
            } => {
                capture.declaration == declaration
                    && capture.ty.null
                    && !capture.ty.undefined
                    && capture.ty.ordinary_capture_payload()
                    && match &capture.printable {
                        Some(exact) => exact == declared,
                        None => guard.is_some_and(|proof| {
                            &proof.entry == declared && &proof.declared == declared
                        }),
                    }
            }
        }
    }
}

/// A source-domain component needs evidence from every actual reader. Missing
/// or unrelated projections keep the previously shared carrier policy, rather
/// than turning an already accepted unrelated reader into a refusal.
fn source_entry_bindings<'a, I>(
    captures: impl Fn() -> I,
    finder: &'a Finder<'_, '_>,
) -> HashSet<u32>
where
    I: Iterator<Item = (&'a InstanceSpan, &'a ClosureCapture)>,
{
    use crate::check::type_projection::PrintableType;
    let mut entries = HashMap::default();
    for (key, capture) in captures() {
        let entry = match &capture.printable {
            Some(PrintableType::DirectEntry(proof)) => SourceEntry::Direct(proof),
            None => {
                let Some(proof) = selected_narrowed_receipt(finder, key, capture).filter(|proof| {
                    proof.entry == proof.declared && !proof.guarded_calls.is_empty()
                }) else {
                    continue;
                };
                SourceEntry::Guarded {
                    declaration: proof.declaration,
                    declared: &proof.declared,
                }
            }
            Some(_) => continue,
        };
        entries
            .entry(capture.declaration.oxc_offset())
            .and_modify(|known: &mut Option<SourceEntry<'_>>| {
                *known = known.and_then(|prior| prior.merge(entry));
            })
            .or_insert(Some(entry));
    }
    for (key, capture) in captures() {
        let offset = capture.declaration.oxc_offset();
        if let Some(Some(entry)) = entries.get(&offset) {
            let guard = capture
                .printable
                .is_none()
                .then(|| selected_narrowed_receipt(finder, key, capture))
                .flatten();
            if !entry.accepts_reader(capture, guard) {
                entries.insert(offset, None);
            }
        }
    }
    entries
        .into_iter()
        .filter_map(|(offset, entry)| entry.map(|_| offset))
        .collect()
}

/// Authenticate the checked source call spans against actual retained direct
/// references. The selected graph still checks each caller, receiver and slot.
fn guarded_capture_edges<'a>(
    finder: &'a Finder<'_, '_>,
    callee: SymbolId,
    binding: SymbolId,
    proof: &'a crate::check::type_projection::NarrowedCapture,
    edges: &mut HashMap<
        (ReferenceId, SymbolId, SymbolId),
        Option<lift_plan::CaptureDomainGuard<'a>>,
    >,
) {
    if proof.guarded_calls.is_empty() {
        return;
    }
    let mut retained = HashMap::default();
    for site in finder.sites.get(&callee).into_iter().flatten() {
        let span = SourceSpan {
            start: site.callee.start,
            end: site.callee.end,
        };
        if let Ok(index) = proof
            .guarded_calls
            .binary_search_by_key(&(span.start, span.end), |proof| {
                (proof.call.start, proof.call.end)
            })
        {
            let caller = finder
                .retained_guarded_callers
                .get(&proof.guarded_calls[index].caller)
                .copied()
                .flatten();
            let reference = site
                .reference
                .filter(|reference| finder.exact_calls.contains(reference));
            retained
                .entry(span)
                .and_modify(|known| *known = None)
                .or_insert(reference.zip(caller));
        }
    }
    if retained.len() != proof.guarded_calls.len() || retained.values().any(Option::is_none) {
        return;
    }
    for (reference, caller) in retained.into_values().flatten() {
        edges
            .entry((reference, binding, caller))
            .and_modify(|known| *known = None)
            .or_insert(Some(lift_plan::CaptureDomainGuard {
                declared: &proof.declared,
                projection: &proof.projection,
            }));
    }
}

/// One exact source reader receipt; its retained routing is still verified by
/// capture_projection::promote before publishing the guarded annotation.
fn selected_narrowed_receipt<'a>(
    finder: &'a Finder<'_, '_>,
    key: &InstanceSpan,
    capture: &ClosureCapture,
) -> Option<&'a crate::check::type_projection::NarrowedCapture> {
    let mut receipts = finder
        .checked
        .function_tags
        .narrowed_capture_projections
        .get(key)?
        .iter()
        .filter(|proof| proof.declaration == capture.declaration);
    let proof = receipts.next()?;
    (receipts.next().is_none() && proof.projection.compatible_with(capture.ty)).then_some(proof)
}

fn selected_capture_projection<'a>(
    capture: &'a ClosureCapture,
    source_sensitive: &HashSet<u32>,
) -> Option<&'a crate::check::type_projection::PrintableType> {
    let printable = capture.printable.as_ref()?;
    (!matches!(
        printable,
        crate::check::type_projection::PrintableType::DirectEntry(_)
    ) || source_sensitive.contains(&capture.declaration.oxc_offset()))
    .then_some(printable)
}

fn census<'s>(
    finder: &'s Finder<'_, '_>,
    facts: &'s HashMap<InstanceSpan, LocalFunction>,
    select: Select,
    homes: &nominal_homes::Homes,
) -> (lift_plan::Census<'s>, HashMap<u32, ClosureCapture>) {
    // Most bindings share one checked representation. Differing ordinary
    // immutable readers require independent, exact selected transports;
    // shared cell or unprojected source storage cannot be split.
    let mut types: HashMap<u32, ClosureCapture> = HashMap::default();
    let mut conflicting: HashSet<u32> = HashSet::default();
    let considered = || {
        facts
            .iter()
            .filter(|(_, function)| select == Select::Rest || function.captures.is_empty())
    };
    let readers = || {
        considered()
            .flat_map(|(key, function)| function.captures.iter().map(move |capture| (key, capture)))
    };
    let source_sensitive = source_entry_bindings(readers, finder);
    for capture in considered().flat_map(|(_, function)| function.captures.iter()) {
        let offset = capture.declaration.oxc_offset();
        match types.get_mut(&offset) {
            Some(known)
                if known.ty != capture.ty
                    || (source_sensitive.contains(&offset)
                        && known.printable != capture.printable) =>
            {
                conflicting.insert(offset);
            }
            Some(known) => {
                known.intersect_entry_projection(capture);
            }
            None => {
                types.insert(offset, capture.clone());
            }
        }
    }
    let mut unsplittable = HashSet::default();
    if !conflicting.is_empty() {
        for (key, function) in considered() {
            for capture in function
                .captures
                .iter()
                .filter(|capture| conflicting.contains(&capture.declaration.oxc_offset()))
            {
                let projected = selected_capture_projection(capture, &source_sensitive).is_some()
                    || finder
                        .checked
                        .function_tags
                        .narrowed_capture_projections
                        .get(key)
                        .is_some_and(|proofs| {
                            proofs
                                .iter()
                                .any(|proof| proof.declaration == capture.declaration)
                        });
                if capture.cell || capture.deferred || !projected {
                    unsplittable.insert(capture.declaration.oxc_offset());
                }
            }
        }
    }
    let splittable = finder
        .bindings
        .iter()
        .filter(|(offset, _)| conflicting.contains(offset) && !unsplittable.contains(offset))
        .map(|(_, (symbol, _))| *symbol)
        .collect();
    let conflicting: HashSet<SymbolId> = finder
        .bindings
        .iter()
        .filter(|(offset, _)| conflicting.contains(offset))
        .map(|(_, (symbol, _))| *symbol)
        .collect();
    let mut capture_types = HashMap::default();
    let mut guarded_edges = HashMap::default();
    let mut missing = HashSet::default();
    let candidates = finder
        .candidates
        .iter()
        .map(|candidate| {
            let mut direct = std::vec::Vec::new();
            for capture in &facts[&candidate.key].captures {
                match finder
                    .bindings
                    .get(&capture.declaration.oxc_offset())
                    .filter(|_| {
                        !finder
                            .ambiguous_generated
                            .contains(&capture.declaration.oxc_offset())
                    }) {
                    Some((symbol, _)) => {
                        direct.push(*symbol);
                        if conflicting.contains(symbol) {
                            let receipt =
                                selected_narrowed_receipt(finder, &candidate.key, capture);
                            let sensitive =
                                source_sensitive.contains(&capture.declaration.oxc_offset());
                            let printable = selected_capture_projection(capture, &source_sensitive);
                            // Only the actual selected guard projection carries the observed
                            // narrower entry into source-sensitive edges. A reader with an
                            // independent full printable type must keep that full domain.
                            let guarded = if sensitive && printable.is_none() {
                                receipt
                            } else {
                                None
                            };
                            if let Some(proof) = guarded {
                                guarded_capture_edges(
                                    finder,
                                    candidate.symbol,
                                    *symbol,
                                    proof,
                                    &mut guarded_edges,
                                );
                            }
                            let narrowed_from = if sensitive {
                                guarded.map(|proof| &proof.entry)
                            } else {
                                receipt.map(|proof| &proof.declared)
                            };
                            let exact = printable.or(guarded.map(|proof| &proof.projection));
                            capture_types.insert(
                                (candidate.symbol, *symbol),
                                lift_plan::CaptureType {
                                    ty: capture.ty,
                                    exact,
                                    narrowed_from,
                                },
                            );
                        }
                    }
                    None => {
                        missing.insert(candidate.symbol);
                    }
                }
            }
            lift_plan::Candidate {
                symbol: candidate.symbol,
                selected: select == Select::Rest || facts[&candidate.key].captures.is_empty(),
                requires_lift: facts[&candidate.key].requires_lift,
                module_initialized: facts[&candidate.key].module_initialized,
                scope: candidate.scope,
                statement: candidate.statement,
                hoisted: candidate.hoisted,
                direct,
                names: finder
                    .names
                    .get(&candidate.symbol)
                    .cloned()
                    .unwrap_or_default(),
            }
        })
        .collect();
    let named: HashMap<SymbolId, SymbolId> = finder
        .names
        .iter()
        .flat_map(|(root, names)| names.iter().map(|name| (*name, *root)))
        .collect();
    let census = lift_plan::Census {
        scoping: finder.scoping,
        order: &finder.order,
        final_phase: select == Select::Rest,
        initialization: &finder.initialization,
        immediate: &finder.immediate,
        held_entries: &finder.held_entries,
        deferred_execution: &finder.deferred_execution,
        candidates,
        // Why every candidate: one no read is left of (never used, or inlined by an earlier
        // pass) is still moved out, because nothing typed its binding.
        sites: finder
            .candidates
            .iter()
            .map(|candidate| candidate.symbol)
            .chain(finder.names.values().flatten().copied())
            .map(|symbol| {
                (
                    symbol,
                    finder
                        .sites
                        .get(&symbol)
                        .into_iter()
                        .flatten()
                        .copied()
                        .collect(),
                )
            })
            .collect(),
        exact_calls: finder.exact_calls.clone(),
        exact_bindings: finder
            .bindings
            .iter()
            .filter_map(|(offset, (symbol, _))| {
                (!finder.repeated_bindings.contains(offset)
                    && finder.exact_bindings.contains(symbol)
                    && finder.scoping.symbol_span(*symbol).start == *offset)
                    .then_some(*symbol)
            })
            .collect(),
        callee_references: finder.callee_references.clone(),
        // A copy is no binding of its own: whoever reads it reads the function it names.
        reads: finder
            .reads
            .iter()
            .map(|read| lift_plan::Read {
                symbol: named.get(&read.symbol).copied().unwrap_or(read.symbol),
                ..*read
            })
            .collect(),
        erased_reads: finder
            .erased_reads
            .iter()
            .map(|(reference, (scope, _))| (*reference, *scope))
            .collect(),
        relocated_reads: homes.references().collect(),
        erased_binding_reads: finder
            .erased_reads
            .iter()
            .filter_map(|(receiver, (_, proof))| {
                let (reference, symbol, execution) = proof.erased_key()?;
                Some((
                    reference,
                    lift_plan::BindingErasure {
                        receiver: *receiver,
                        symbol,
                        execution,
                    },
                ))
            })
            .collect(),
        strict_reads: finder
            .erased_reads
            .iter()
            .filter(|(_, (_, proof))| proof.needs_projection())
            .map(|(reference, _)| *reference)
            .chain(homes.references().map(|(reference, _)| reference))
            .collect(),
        enum_fragments: finder.enum_fragments.clone(),
        deferred_reads: finder
            .deferred_reads
            .iter()
            .filter_map(|(reference, (execution, proof))| {
                let symbol = proof.symbol();
                let starts: std::vec::Vec<_> = finder
                    .enum_fragments
                    .get(&symbol)?
                    .iter()
                    .map(|fragment| fragment.span.start)
                    .collect();
                let groups = proof.groups(finder.enum_inventory.as_ref()?, &starts)?;
                Some((
                    *reference,
                    lift_plan::EnumReadQuery {
                        execution: *execution,
                        symbol,
                        member: proof.member().to_string(),
                        groups,
                    },
                ))
            })
            .collect(),
        projection_routes: finder
            .candidates
            .iter()
            .filter(|candidate| {
                finder
                    .checked
                    .function_tags
                    .narrowed_capture_projections
                    .get(&candidate.key)
                    .is_some_and(|proofs| proofs.iter().any(|proof| proof.home_calls.is_some()))
            })
            .map(|candidate| candidate.symbol)
            .collect(),
        functionish: finder.functionish.clone(),
        declared_end: finder.declared_end.clone(),
        conflicting,
        splittable,
        capture_types,
        guarded_capture_edges: guarded_edges
            .into_iter()
            .filter_map(|(edge, proof)| proof.map(|proof| (edge, proof)))
            .collect(),
        missing,
    };
    (census, types)
}

fn plan(
    finder: &Finder<'_, '_>,
    facts: &HashMap<InstanceSpan, LocalFunction>,
    select: Select,
    homes: &nominal_homes::Homes,
) -> anyhow::Result<Option<LocalPlan>> {
    let (census, types) = census(finder, facts, select, homes);
    let mut result = std::vec::Vec::new();
    let mut planned = lift_plan::plan(&census).map_err(|refusal| {
        typeudon_hir::Unsupported::reject_at(
            typeudon_hir::Origin {
                start: refusal.statement.start,
                end: refusal.statement.end,
            },
            match refusal.reason {
                lift_plan::RefusalReason::Early => "a local function or its captured binding may be read before initialization through its callers",
                lift_plan::RefusalReason::Unproved => "a local function's initialization cannot be established at every invocation",
                lift_plan::RefusalReason::Transport => "a local function's captured binding cannot be transported through its actual callers",
                lift_plan::RefusalReason::CaptureRepresentation => "a local function's captured binding has incompatible checked representations through its selected callers",
            },
        )
    })?;
    let lexical_blocked = finder
        .candidates
        .iter()
        .filter(|candidate| planned.lexical_blocked.contains(&candidate.symbol))
        .filter_map(|candidate| candidate.binding.map(|(address, _)| address))
        .collect();
    let mut forwarding = Forwarding::default();
    let mut projection_components = ProjectionComponents::default();
    let mut by_binding = HashMap::default();
    for (&offset, (symbol, name)) in &finder.bindings {
        by_binding.entry(*symbol).or_insert((offset, name));
    }
    let mut by_function = HashMap::default();
    for candidate in &finder.candidates {
        by_function.entry(candidate.symbol).or_insert(candidate.key);
    }
    let source_capture = |function: SymbolId, offset: u32| {
        let key = by_function.get(&function)?;
        facts
            .get(key)?
            .captures
            .iter()
            .find(|capture| capture.declaration.oxc_offset() == offset)
    };
    let mut component_types = HashMap::<lift_plan::CaptureSlot, ClosureCapture>::default();
    for (&slot, origins) in &planned.capture_components.origins {
        let Some(&(offset, _)) = by_binding.get(&slot.1) else {
            typeudon_hir::bail_unsupported!(
                "a distinct capture component has no retained checked binding"
            );
        };
        for &origin in origins {
            let Some(capture) = source_capture(origin, offset) else {
                typeudon_hir::bail_unsupported!(
                    "a distinct capture component has no retained checked source reader"
                );
            };
            match component_types.get_mut(&slot) {
                Some(known) => {
                    typeudon_hir::ensure_supported!(
                        known.ty == capture.ty
                            && known.declaration == capture.declaration
                            && !capture.cell
                            && !capture.deferred,
                        "a distinct capture component has incompatible checked source readers"
                    );
                    known.intersect_entry_projection(capture);
                }
                None => {
                    component_types.insert(slot, capture.clone());
                }
            }
        }
    }
    for (symbol, plan) in planned.lifts {
        let mut captures = std::vec::Vec::new();
        for captured in plan {
            let Some(&(offset, name)) = by_binding.get(&captured) else {
                return Ok(None);
            };
            let capture = if let Some(&component) =
                planned.capture_components.slots.get(&(symbol, captured))
            {
                let Some(common) = component_types.get(&(component, captured)) else {
                    typeudon_hir::bail_unsupported!(
                        "a distinct capture component has no checked representation"
                    );
                };
                // Direct reader facts belong to that reader. A pure forwarder
                // carries the component's agreed representation, never a reader
                // from the other lexical branch.
                let mut capture = source_capture(symbol, offset).unwrap_or(common).clone();
                capture.printable = common.printable.clone();
                capture.body_guarded |= common.body_guarded;
                let slot = (symbol, capture.declaration);
                projection_components.slots.insert(slot, component);
                if planned
                    .capture_components
                    .guarded_components
                    .contains(&(component, captured))
                {
                    projection_components.guarded.insert(slot);
                }
                if let Some(targets) = planned
                    .capture_components
                    .guarded_transports
                    .get(&(component, captured))
                {
                    projection_components
                        .transport
                        .entry((component, capture.declaration))
                        .or_insert_with(|| targets.clone());
                }
                capture
            } else {
                let Some(capture) = types.get(&offset) else {
                    return Ok(None);
                };
                capture.clone()
            };
            typeudon_hir::ensure_supported!(
                !capture.body_guarded || capture.printable.is_some(),
                "a declared capture entry has incompatible checked source reader domains"
            );
            if let Some(sites) = planned.forwarding.remove(&(symbol, captured)) {
                forwarding.insert((symbol, capture.declaration), (captured, sites));
            }
            captures.push((name.clone(), capture));
        }
        result.push((symbol, captures));
    }
    let mut recursive_return_symbols = finder.recursive_symbols();
    recursive_return_symbols.extend(planned.mutual_recursive_symbols);
    Ok(Some((
        result,
        lexical_blocked,
        planned.erased_reads,
        planned.deferred_reads,
        planned.observations,
        planned.projection_routes,
        projection_components,
        planned.strict_lifts,
        planned.entry_projections,
        forwarding,
        planned.relocated_homes,
        planned.relocated_lifts,
        recursive_return_symbols,
    )))
}

impl<'a> Traverse<'a, ()> for Lifts<'a> {
    fn enter_program(&mut self, _: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.observations.name_all(ctx);
        self.nominal_homes.name_all(ctx);
        for lift in &mut self.lifts {
            for (source, capture) in &lift.captures {
                let slot = (lift.symbol, capture.declaration);
                let name = if let Some((binding, sites)) = self.forwarding.remove(&slot) {
                    let fresh = ctx.generate_uid_name("capture").to_string();
                    for reference in sites.reads {
                        self.forwarded_reads
                            .insert(reference, (binding, fresh.clone()));
                    }
                    for (reference, _) in sites.arguments {
                        self.forwarded
                            .insert((reference, capture.declaration), fresh.clone());
                    }
                    fresh
                } else {
                    source.clone()
                };
                lift.parameters.push(name);
            }
            lift.name = ctx
                .generate_uid_in_root_scope("lifted", SymbolFlags::Function)
                .name
                .to_string();
        }
    }

    fn enter_ts_type_alias_declaration(
        &mut self,
        declaration: &mut TSTypeAliasDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.nominal_homes
            .name_type_declaration(declaration.span, &mut declaration.id, ctx);
    }

    fn enter_ts_interface_declaration(
        &mut self,
        declaration: &mut TSInterfaceDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.nominal_homes
            .name_type_declaration(declaration.span, &mut declaration.id, ctx);
    }

    fn enter_ts_type(&mut self, ty: &mut TSType<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.nominal_homes.consume_query(ty, ctx);
    }

    fn enter_ts_enum_declaration(
        &mut self,
        declaration: &mut TSEnumDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.nominal_homes.name_declaration(declaration, ctx);
    }

    fn enter_identifier_reference(
        &mut self,
        identifier: &mut IdentifierReference<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.nominal_homes.consume_reference(identifier, ctx);
        if let Some(reference) = identifier.reference_id.get()
            && let Some((binding, name)) = self.forwarded_reads.get(&reference)
            && resolved_read(identifier, reference, ctx.current_scope_id(), ctx.scoping())
                .is_some_and(|declaration| declaration.symbol == *binding)
        {
            identifier.name = ctx.allocator().alloc_str(name).into();
            self.forwarded_reads.remove(&reference);
        }
    }

    fn enter_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        // A shorthand key is an authored property, independent of its value binding.
        if property.shorthand
            && let Expression::Identifier(value) = &property.value
            && value
                .reference_id
                .get()
                .is_some_and(|id| self.forwarded_reads.contains_key(&id))
        {
            property.shorthand = false;
        }
    }

    fn enter_function(&mut self, function: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.in_generator += u32::from(self.generators_left && function.generator);
    }

    fn exit_function(&mut self, function: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.in_generator -= u32::from(self.generators_left && function.generator);
    }

    fn exit_statements(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if self.in_generator > 0 {
            return;
        }
        let mut position = 0;
        while position < statements.len() {
            if self.nominal_homes.take(statements, position) {
                continue;
            }
            if self.removed.contains(&statements[position].span().start) {
                statements.remove(position);
                continue;
            }
            let Some(&lift) = self.statements.get(&statements[position].span().start) else {
                position += 1;
                continue;
            };
            let void = self.lifts[lift].signature.return_kind == ReturnKind::Void;
            let taken = statements.remove(position);
            // What the function captured, read where it was made.
            let lifted = &mut self.lifts[lift];
            for ((name, _), entry) in lifted.captures.iter().zip(&mut lifted.capture_entries) {
                let crate::hir::CaptureEntry::Snapshot(created) = entry else {
                    continue;
                };
                let name: &'a str = ctx.allocator().alloc_str(name);
                let at = self.next;
                self.next += 1;
                *created = at;
                let read = Expression::new_identifier(Span::new(at, at), name, ctx);
                let void = Expression::new_unary_expression(SPAN, UnaryOperator::Void, read, ctx);
                statements.insert(
                    position,
                    Statement::new_expression_statement(SPAN, void, ctx),
                );
                position += 1;
            }
            let (params, body, is_async, return_type) = match taken {
                Statement::FunctionDeclaration(function) => {
                    let function = function.unbox();
                    (
                        function.params,
                        function
                            .body
                            .expect("a declaration that is lifted has a body"),
                        function.r#async,
                        function.return_type,
                    )
                }
                Statement::VariableDeclaration(declaration) => {
                    let mut declaration = declaration.unbox();
                    let init = declaration
                        .declarations
                        .remove(0)
                        .init
                        .expect("a declaration that is lifted has an initializer");
                    match init {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let arrow = arrow.unbox();
                            let body = parameters::arrow_body(arrow.body, void, ctx);
                            (arrow.params, body, arrow.r#async, arrow.return_type)
                        }
                        Expression::FunctionExpression(function) => {
                            let function = function.unbox();
                            (
                                function.params,
                                function.body.expect("a function expression has a body"),
                                function.r#async,
                                function.return_type,
                            )
                        }
                        _ => unreachable!("a lifted declaration holds a function"),
                    }
                }
                _ => unreachable!("a lifted statement declares a function"),
            };
            self.moved.push(Moved {
                lift,
                params,
                return_type: return_type.and_then(|annotation| {
                    if self
                        .nominal_homes
                        .retains_type(&annotation, self.source, ctx)
                    {
                        Some(annotation)
                    } else {
                        let lift = &self.lifts[lift];
                        super::synthesized_functions::retained_return_annotation(
                            lift.written_return.as_ref()?,
                            &annotation,
                            self.source,
                            &lift.signature,
                            ctx.allocator(),
                        )
                    }
                }),
                body,
                is_async,
            });
        }
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Expression::StaticMemberExpression(member) = expression
            && let Some(reference) = super::enums::ErasedEnumRead::receiver_reference(member)
            && let Some(written) = self
                .observations
                .read(reference, member, ctx, &mut self.next)
        {
            match written {
                Ok(written) => *expression = written,
                Err(span) => {
                    self.erased_failure.get_or_insert(span);
                }
            }
            return;
        }
        if let Some(reference) = super::enums::DirectRead::receiver_reference(expression)
            && let Some(proof) = self.erased_reads.remove(&reference)
        {
            if let Some(written) = proof.materialize(expression, ctx) {
                *expression = written;
            } else {
                self.erased_failure.get_or_insert(proof.span());
            }
            return;
        }
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let Expression::Identifier(identifier) = &call.callee else {
            return;
        };
        let Some(reference) = identifier.reference_id.get() else {
            return;
        };
        let Some(symbol) = ctx.scoping().get_reference(reference).symbol_id() else {
            return;
        };
        let Some(&lift) = self.plans.get(&symbol) else {
            return;
        };
        let offset = self.next;
        self.next += 1;
        let name: &'a str = ctx.allocator().alloc_str(&self.lifts[lift].name);
        call.callee = Expression::new_identifier(Span::new(offset, offset), name, ctx);
        let mut arguments = Vec::with_capacity_in(
            self.lifts[lift].captures.len()
                + self.lifts[lift].observations.len()
                + call.arguments.len(),
            ctx,
        );
        let mut retained_transport = self.lifts[lift].has_only_source_arguments()
            || self.lifts[lift].guarded_presence
            || self.lifts[lift].checked_transport
            || self.lifts[lift]
                .capture_entries
                .contains(&crate::hir::CaptureEntry::Invocation);
        for (captured, capture) in &self.lifts[lift].captures {
            let forwarded = self.forwarded.remove(&(reference, capture.declaration));
            let captured: &'a str = ctx
                .allocator()
                .alloc_str(forwarded.as_ref().unwrap_or(captured));
            let at = self.next;
            self.next += 1;
            let argument = Expression::new_identifier(Span::new(at, at), captured, ctx);
            let Expression::Identifier(identifier) = &argument else {
                unreachable!("a lifted capture argument is an identifier");
            };
            self.arguments.push((
                CheckedSite::of_oxc_ident(identifier),
                capture.entry_reads().to_vec(),
                capture.entry_observation(),
            ));
            if CaptureOrigins::retained_binding(capture)
                && let Some(Some(declaration)) = self
                    .binding_addresses
                    .get(&capture.declaration.oxc_offset())
            {
                self.capture_arguments
                    .push((identifier.unstable_address(), *declaration));
                retained_transport = true;
            }
            arguments.push(Argument::from(argument));
        }
        for &observation in &self.lifts[lift].observations {
            let Some(argument) =
                self.observations
                    .argument(observation, reference, ctx, &mut self.next)
            else {
                self.erased_failure.get_or_insert(call.span);
                return;
            };
            arguments.push(Argument::from(argument));
        }
        arguments.extend(std::mem::replace(&mut call.arguments, Vec::new_in(ctx)));
        call.arguments = arguments;
        if retained_transport {
            self.direct_calls.push((call.unstable_address(), lift));
        }
        self.callees.push((offset, lift));
        self.calls.push(SourceSpan {
            start: call.span.start,
            end: call.span.end,
        });
    }
}

/// The reads of the module functions that calls were rewritten to, by the offset of each callee.
struct Reads {
    callees: HashMap<u32, u32>,
    found: std::vec::Vec<(ReferenceId, u32)>,
}

impl<'a> Visit<'a> for Reads {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        if let Some(function) = self.callees.get(&identifier.span.start)
            && let Some(reference) = identifier.reference_id.get()
        {
            self.found.push((reference, *function));
        }
    }
}

/// A signature whose run-time local representation was intentionally deferred must be
/// gone from the retained syntax after the final direct-lift pass.
pub(super) fn require_lifts(program: &Program<'_>, checked: &CheckedSource) -> anyhow::Result<()> {
    struct Retained<'s> {
        required: &'s HashSet<InstanceSpan>,
        found: bool,
    }
    impl<'a> Visit<'a> for Retained<'_> {
        fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
            self.found |= InstanceSpan::from_oxc(arrow.span)
                .is_some_and(|site| self.required.contains(&site));
            walk::walk_arrow_function_expression(self, arrow);
        }
        fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
            self.found |= InstanceSpan::from_oxc(function.span)
                .is_some_and(|site| self.required.contains(&site));
            walk::walk_function(self, function, flags);
        }
    }
    let required = &checked.function_tags.required_local_lifts;
    if !required.is_empty() {
        let mut retained = Retained {
            required,
            found: false,
        };
        retained.visit_program(program);
        if retained.found {
            typeudon_hir::bail_unsupported!("a deferred local function has no proven direct lift");
        }
    }
    Ok(())
}
