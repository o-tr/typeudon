//! Authenticated authored type queries crossing a moved function's lexical home.
use super::*;
use oxc_ast_visit::{Visit, walk};
use oxc_syntax::reference::{ReferenceFlags, ReferenceId};
use typeudon_frontend_registration::site::Site as CheckedSite;

pub(super) fn type_read(flags: ReferenceFlags) -> bool {
    !flags.is_value() && (flags.is_type() || flags.is_value_as_type())
}

#[derive(Clone, PartialEq)]
pub(super) struct QueryProjection {
    pub(super) reference: ReferenceId,
    pub(super) symbol: SymbolId,
    pub(super) operand: Span,
    pub(super) binding: CheckedSite<typeudon_frontend_registration::site::Ident>,
    ty: Option<typeudon_frontend_registration::check::type_projection::PrintableType>,
}

pub(super) fn query_root<'a, 's>(
    query: &'s TSTypeQuery<'a>,
) -> Option<&'s IdentifierReference<'a>> {
    match &query.expr_name {
        TSTypeQueryExprName::IdentifierReference(identifier) => Some(identifier),
        TSTypeQueryExprName::QualifiedName(name) => {
            let mut left = &name.left;
            loop {
                match left {
                    TSTypeName::IdentifierReference(identifier) => return Some(identifier),
                    TSTypeName::QualifiedName(name) => left = &name.left,
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

impl QueryProjection {
    pub(super) fn matches_type(
        &self,
        ty: &typeudon_frontend_registration::check::type_projection::PrintableType,
    ) -> bool {
        self.ty.as_ref() == Some(ty)
    }

    pub(super) fn prove(
        query: &TSTypeQuery<'_>,
        checked: &CheckedSource,
        scoping: &Scoping,
    ) -> Option<Self> {
        let proof = Self::checked_occurrence(query, checked, scoping)?;
        (proof.ty.is_some()
            && proof.binding == CheckedSite::of_oxc_ident_span(scoping.symbol_span(proof.symbol)))
        .then_some(proof)
    }

    /// The actual checker occurrence and the value declaration it names.
    /// A stable root can have a type declaration as its primary semantic
    /// span; the caller must check the exact value site in the root census.
    fn checked_occurrence(
        query: &TSTypeQuery<'_>,
        checked: &CheckedSource,
        scoping: &Scoping,
    ) -> Option<Self> {
        // Type arguments can have independent declaration dependencies.
        if query.type_arguments.is_some() {
            return None;
        }
        let operand = query_root(query)?;
        let reference = operand.reference_id.get()?;
        let semantic = scoping.get_reference(reference);
        let symbol = semantic.symbol_id()?;
        if !type_read(semantic.flags()) {
            return None;
        }
        let proof = checked
            .references
            .type_query_projections
            .get(&CheckedSite::of_oxc_query(query))?;
        if proof.operand != CheckedSite::of_oxc_ident(operand) {
            return None;
        }
        Some(Self {
            reference,
            symbol,
            operand: operand.span,
            binding: proof.binding,
            ty: proof.ty.clone(),
        })
    }
}

/// Actual authored value-as-type occurrences, even when the checker cannot
/// print them. Only a selected lift crossing the binding's lexical home
/// requires a projection: an owned or module binding remains in its home.
#[derive(Default)]
pub(super) struct Queries {
    occurrences: HashMap<ReferenceId, (Span, SymbolId, Option<QueryProjection>)>,
}
impl Queries {
    pub(super) fn record(
        &mut self,
        query: &TSTypeQuery<'_>,
        checked: &CheckedSource,
        scoping: &Scoping,
    ) {
        let Some(operand) = query_root(query) else {
            return;
        };
        let Some(reference) = operand.reference_id.get() else {
            return;
        };
        let semantic = scoping.get_reference(reference);
        let Some(symbol) = semantic.symbol_id() else {
            return;
        };
        if type_read(semantic.flags()) {
            let proof = if scoping.symbol_scope_id(symbol) == scoping.root_scope_id() {
                QueryProjection::checked_occurrence(query, checked, scoping)
            } else {
                QueryProjection::prove(query, checked, scoping)
            };
            self.occurrences
                .entry(reference)
                .and_modify(|entry| entry.2 = None)
                .or_insert((query.span, symbol, proof));
        }
    }

    /// The same exact checked query occurrence can remain at its stable
    /// root value declaration; unlike crossing projections, this is optional
    /// evidence and does not authorize moving or evaluating the value.
    pub(super) fn root_occurrences<'s>(
        &'s self,
        scoping: &'s Scoping,
    ) -> impl Iterator<Item = (Span, &'s QueryProjection)> + 's {
        self.occurrences
            .values()
            .filter_map(move |(span, symbol, proof)| {
                (scoping.symbol_scope_id(*symbol) == scoping.root_scope_id())
                    .then_some((*span, proof.as_ref()?))
            })
    }

    pub(super) fn select(
        &self,
        scoping: &Scoping,
        scopes: &HashSet<ScopeId>,
        relocated: &HashSet<SymbolId>,
    ) -> anyhow::Result<HashMap<Span, QueryProjection>> {
        let mut result = HashMap::default();
        for (&reference, (span, symbol, proof)) in &self.occurrences {
            let declared = scoping.symbol_scope_id(*symbol);
            if declared == scoping.root_scope_id() || relocated.contains(symbol) {
                continue;
            }
            let crosses = scoping
                .scope_ancestors(scoping.get_reference(reference).scope_id())
                .any(|scope| {
                    scopes.contains(&scope)
                        && !scoping
                            .scope_ancestors(declared)
                            .any(|ancestor| ancestor == scope)
                });
            if !crosses {
                continue;
            }
            let Some(proof) = proof else {
                typeudon_hir::bail_unsupported!(
                    "a lifted authored type query has no exact lexical value-type projection"
                );
            };
            if result.insert(*span, proof.clone()).is_some() {
                typeudon_hir::bail_unsupported!(
                    "a lifted authored type query has ambiguous source occurrences"
                );
            }
        }
        Ok(result)
    }
}

/// Inventory only actual retained function-expression scopes selected for
/// relocation, with an explicit proof for any discarded authored annotation.
/// The tagged and closure routes consume the same exact query receipts.
pub(super) fn moved_function_queries<'a>(
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    selected: impl Fn(Span) -> bool,
    discarded_annotation: impl Fn(&BindingPattern<'a>) -> bool,
) -> anyhow::Result<PreparedQueries> {
    struct Census<'s, Selected, Discarded> {
        checked: &'s CheckedSource,
        scoping: &'s Scoping,
        selected: Selected,
        discarded: Discarded,
        scopes: HashSet<ScopeId>,
        queries: Queries,
    }
    impl<Selected: Fn(Span) -> bool, Discarded> Census<'_, Selected, Discarded> {
        fn scope(&mut self, span: Span, scope: Option<ScopeId>) {
            if (self.selected)(span)
                && let Some(scope) = scope
            {
                self.scopes.insert(scope);
            }
        }
    }
    impl<'a, Selected, Discarded> Visit<'a> for Census<'_, Selected, Discarded>
    where
        Selected: Fn(Span) -> bool,
        Discarded: Fn(&BindingPattern<'a>) -> bool,
    {
        fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
            self.scope(arrow.span, arrow.scope_id.get());
            walk::walk_arrow_function_expression(self, arrow);
        }
        fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
            if function.r#type == FunctionType::FunctionExpression {
                self.scope(function.span, function.scope_id.get());
            }
            walk::walk_function(self, function, flags);
        }
        fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
            if declarator.type_annotation.is_some() && (self.discarded)(&declarator.id) {
                self.visit_binding_pattern(&declarator.id);
                if let Some(init) = &declarator.init {
                    self.visit_expression(init);
                }
            } else {
                walk::walk_variable_declarator(self, declarator);
            }
        }
        fn visit_formal_parameter(&mut self, parameter: &FormalParameter<'a>) {
            if parameter.type_annotation.is_some() && (self.discarded)(&parameter.pattern) {
                // The binding proof excludes decorators and default initializers.
                self.visit_binding_pattern(&parameter.pattern);
            } else {
                walk::walk_formal_parameter(self, parameter);
            }
        }
        fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
            self.queries.record(query, self.checked, self.scoping);
            walk::walk_ts_type_query(self, query);
        }
    }
    let mut census = Census {
        checked,
        scoping,
        selected,
        discarded: discarded_annotation,
        scopes: HashSet::default(),
        queries: Queries::default(),
    };
    census.visit_program(program);
    let selected = census
        .queries
        .select(scoping, &census.scopes, &HashSet::default())?;
    Ok(PreparedQueries::new(selected))
}

/// A selected source query must be consumed exactly once before its home changes.
#[derive(Default)]
pub(super) struct PreparedQueries {
    pending: HashMap<Span, QueryProjection>,
    retained: std::collections::BTreeSet<(u32, u32)>,
}

impl PreparedQueries {
    pub(super) fn new(pending: HashMap<Span, QueryProjection>) -> Self {
        Self {
            pending,
            retained: Default::default(),
        }
    }

    pub(super) fn consume<'a>(&mut self, ty: &mut TSType<'a>, ctx: &TraverseCtx<'a, ()>) {
        let TSType::TSTypeQuery(query) = ty else {
            return;
        };
        let span = query.span;
        let Some(proof) = self.pending.get(&span) else {
            return;
        };
        let Some(operand) = query_root(query) else {
            return;
        };
        if operand.span != proof.operand
            || operand.reference_id.get() != Some(proof.reference)
            || ctx.scoping().get_reference(proof.reference).symbol_id() != Some(proof.symbol)
        {
            return;
        }
        let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
        if let Some(projected) = proof
            .ty
            .as_ref()
            .and_then(|ty| super::synthesized_functions::exact_type(ty, &builder))
        {
            *ty = projected;
            self.pending.remove(&span);
            self.retained.insert((span.start, span.end));
        }
    }

    pub(super) fn retains_type(&self, annotation: &TSTypeAnnotation<'_>) -> bool {
        self.retained
            .range((annotation.span.start, 0)..=(annotation.span.end, u32::MAX))
            .any(|(_, end)| *end <= annotation.span.end)
    }

    pub(super) fn finish(self) -> anyhow::Result<()> {
        if !self.pending.is_empty() {
            typeudon_hir::bail_unsupported!(
                "a moved authored type query could not consume every authenticated occurrence"
            );
        }
        Ok(())
    }
}
