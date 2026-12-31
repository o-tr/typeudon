//! Shared substitution of checker-authenticated captured literal constants.
use super::*;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use typeudon_hir::constant::{Constant, same_ordinary_scalar};
use typeudon_semantics::constant::evaluate_closed_ordinary_source;

#[derive(Default)]
pub(super) struct CapturedLiterals<'a> {
    values: HashMap<SymbolId, Expression<'a>>,
}

impl<'a> CapturedLiterals<'a> {
    /// The checker has decided which source constants may be captured as literals.
    pub(super) fn collect(
        &mut self,
        declaration: &VariableDeclaration<'a>,
        scoping: &Scoping,
        constants: &HashSet<SourceOffset>,
        allocator: &'a Allocator,
    ) {
        self.collect_selected(declaration, scoping, constants, allocator, |_| true);
    }

    fn collect_selected(
        &mut self,
        declaration: &VariableDeclaration<'a>,
        scoping: &Scoping,
        constants: &HashSet<SourceOffset>,
        allocator: &'a Allocator,
        selected: impl Fn(&BindingIdentifier<'a>) -> bool,
    ) {
        if declaration.kind != VariableDeclarationKind::Const {
            return;
        }
        let root = scoping.root_scope_id();
        for declarator in &declaration.declarations {
            let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                continue;
            };
            let (Some(symbol), Some(init)) = (id.symbol_id.get(), &declarator.init) else {
                continue;
            };
            if selected(id)
                && constants.contains(&SourceOffset(id.span.start))
                && scoping.symbol_scope_id(symbol) != root
            {
                self.values.insert(symbol, init.clone_in(allocator));
            }
        }
    }

    /// A read crosses the function boundary only if its exact resolved declaration
    /// is outside that function. The literal keeps the checker-typed read's span.
    pub(super) fn read(
        &self,
        identifier: &IdentifierReference<'a>,
        scoping: &Scoping,
        inner: ScopeId,
        allocator: &'a Allocator,
    ) -> Option<Expression<'a>> {
        let literal = self.value(identifier.reference_id.get()?, scoping, inner)?;
        let mut literal = literal.clone_in(allocator);
        match &mut literal {
            Expression::NumericLiteral(value) => value.span = identifier.span,
            Expression::StringLiteral(value) => value.span = identifier.span,
            Expression::BooleanLiteral(value) => value.span = identifier.span,
            _ => {}
        }
        Some(literal)
    }

    /// The same checker-authenticated literal at an exact current read without cloning it.
    /// A direct lift still has to prove the captured declaration initialized at every call.
    pub(super) fn value(
        &self,
        reference: oxc_syntax::reference::ReferenceId,
        scoping: &Scoping,
        inner: ScopeId,
    ) -> Option<&Expression<'a>> {
        let symbol = scoping.get_reference(reference).symbol_id()?;
        let literal = self.values.get(&symbol)?;
        outside_function(scoping, scoping.symbol_scope_id(symbol), inner).then_some(literal)
    }

    pub(super) fn replace_body(
        &self,
        body: &mut FunctionBody<'a>,
        scoping: &Scoping,
        inner: ScopeId,
        allocator: &'a Allocator,
    ) {
        if !self.values.is_empty() {
            BodySubstitution {
                literals: self,
                scoping,
                inner,
                allocator,
            }
            .visit_function_body(body);
        }
    }
}

/// A held function's existing literal substitution used to run after direct
/// local lifts. If a surrounding lift would orphan that original read, perform
/// the same materialization while its actual lexical declaration still exists.
/// Only independent occurrence-time initialization and checked ordinary scalar
/// equality authorize this substitution; the later direct-lift plan still owns
/// the actual movement and every call/escape decision.
pub(super) fn materialize_nested_before_lifts<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    source: Option<&super::ordinary_scalar_reads::SourceReads<'a>>,
) -> bool {
    let Some(source) = source else {
        return false;
    };
    let tags = &checked.function_tags;
    if tags.literal_constants.is_empty()
        || tags.local_functions.is_empty()
        || (tags.functions.is_empty() && tags.closure_functions.is_empty())
    {
        return false;
    }
    let eligible = source.elided_literal_reads(checked);
    if eligible.is_empty() {
        return false;
    }
    let initialized = super::lexical_timeline::initialized_reads(
        program,
        scoping,
        eligible.values().copied().collect(),
        |address, _| eligible.contains_key(&address),
        |read| source.undefined_read(read),
    );
    if initialized.is_empty() {
        return false;
    }
    let homes = super::capture_transport::CaptureHomes::of(program);
    let mut reads = HashMap::default();
    let mut declarations = HashSet::default();
    for (address, proof) in initialized {
        if eligible.get(&address) == Some(&proof.declaration)
            && let Some((declaration, _)) = source.capture_sites(address)
            && let Some(home) = homes.held_literal_home(
                &proof,
                typeudon_frontend_registration::site::InstancePosition {
                    instance: declaration.instance(),
                    offset: declaration.start(),
                },
                checked,
                scoping,
            )
            && let Some(expected) = source.elided_literal(address, checked)
        {
            reads.insert(address, (home, expected));
            declarations.insert(proof.declaration);
        }
    }
    if reads.is_empty() {
        return false;
    }
    let mut collector = SelectedLiterals {
        literals: CapturedLiterals::default(),
        scoping,
        checked,
        allocator,
        declarations,
    };
    collector.visit_program(program);
    // The actual selected initializer is evaluated only once per lexical binding,
    // even when a held body has many occurrences of a long literal.
    let values = collector
        .literals
        .values
        .iter()
        .filter_map(|(&symbol, expression)| {
            if !typeudon_frontend_registration::syntax_effects::is_primitive_literal(expression) {
                return None;
            }
            evaluate_closed_ordinary_source(expression, &mut |node| {
                checked.ordinary_source_constant_operand(node)
            })
            .map(|value| (symbol, value))
        })
        .collect();
    let mut pass = AuthenticatedSubstitution {
        literals: &collector.literals,
        values,
        reads,
        scoping,
        allocator,
        changed: false,
    };
    pass.visit_program(program);
    pass.changed
}

struct SelectedLiterals<'s, 'a> {
    literals: CapturedLiterals<'a>,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    allocator: &'a Allocator,
    declarations: HashSet<Address>,
}

impl<'a> Visit<'a> for SelectedLiterals<'_, 'a> {
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        self.literals.collect_selected(
            declaration,
            self.scoping,
            &self.checked.function_tags.literal_constants,
            self.allocator,
            |binding| self.declarations.contains(&binding.unstable_address()),
        );
        walk::walk_variable_declaration(self, declaration);
    }
}

struct AuthenticatedSubstitution<'s, 'a> {
    literals: &'s CapturedLiterals<'a>,
    reads: HashMap<Address, (ScopeId, &'s Constant)>,
    values: HashMap<SymbolId, Constant>,
    scoping: &'s Scoping,
    allocator: &'a Allocator,
    changed: bool,
}

impl<'a> VisitMut<'a> for AuthenticatedSubstitution<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        let substituted = substitute_expression(expression, |identifier| {
            let (home, expected) = self.reads.remove(&identifier.unstable_address())?;
            let symbol = self
                .scoping
                .get_reference(identifier.reference_id.get()?)
                .symbol_id()?;
            if !same_ordinary_scalar(expected, self.values.get(&symbol)?) {
                return None;
            }
            self.literals
                .read(identifier, self.scoping, home, self.allocator)
        });
        if substituted {
            self.changed = true;
        } else {
            walk_mut::walk_expression(self, expression);
        }
    }

    fn visit_object_property(&mut self, property: &mut ObjectProperty<'a>) {
        walk_mut::walk_object_property(self, property);
        finish_property(property);
    }
}

/// Whether the resolved declaration remains outside the function that is about to move.
pub(super) fn outside_function(scoping: &Scoping, declared: ScopeId, inner: ScopeId) -> bool {
    !scoping
        .scope_ancestors(declared)
        .any(|scope| scope == inner)
}

/// A rewritten non-identifier value is no longer the shorthand's name.
/// This is the current AST invariant, not a new property admission rule.
pub(super) fn finish_property(property: &mut ObjectProperty<'_>) {
    if property.shorthand && !matches!(property.value, Expression::Identifier(_)) {
        property.shorthand = false;
    }
}

struct BodySubstitution<'s, 'a> {
    literals: &'s CapturedLiterals<'a>,
    scoping: &'s Scoping,
    inner: ScopeId,
    allocator: &'a Allocator,
}

/// Both existing held-body substitution and early authenticated transport
/// replace an actual identifier expression through the same literal emitter.
fn substitute_expression<'a>(
    expression: &mut Expression<'a>,
    literal: impl FnOnce(&IdentifierReference<'a>) -> Option<Expression<'a>>,
) -> bool {
    let Expression::Identifier(identifier) = expression else {
        return false;
    };
    let Some(value) = literal(identifier) else {
        return false;
    };
    *expression = value;
    true
}

impl<'a> VisitMut<'a> for BodySubstitution<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if !substitute_expression(expression, |identifier| {
            self.literals
                .read(identifier, self.scoping, self.inner, self.allocator)
        }) {
            walk_mut::walk_expression(self, expression);
        }
    }

    fn visit_object_property(&mut self, property: &mut ObjectProperty<'a>) {
        walk_mut::walk_object_property(self, property);
        finish_property(property);
    }
}
