//! Retained lexical dependency receipt census. The checker decides source
//! domains; this consumer authenticates actual source identities and syntax.
use super::*;
use crate::check::type_projection::{RetainedScalarAlias, ScalarDependencyKind};

pub(in crate::tsnormalize) struct DependencyValue<'s, 'a> {
    pub name: &'s BindingIdentifier<'a>,
    pub node: oxc_syntax::node::NodeId,
    pub span: Span,
    pub annotation: Option<&'s TSTypeAnnotation<'a>>,
    pub initializer: Option<&'s Expression<'a>>,
    pub immutable: bool,
}

#[derive(Default)]
pub(in crate::tsnormalize) struct ScalarAliasInventory {
    expected_references: std::collections::BTreeMap<(u32, u32), RetainedScalarAlias>,
    expected_declarations: HashMap<SourceSpan, RetainedScalarAlias>,
    paired_bindings: HashMap<SourceSpan, Option<SymbolId>>,
    valid_applications: HashSet<SourceSpan>,
    resolved_references: HashMap<SourceSpan, SymbolId>,
    valid_references: HashSet<SourceSpan>,
    valid_declarations: HashSet<SourceSpan>,
    repeated_references: HashSet<SourceSpan>,
    repeated_declarations: HashSet<SourceSpan>,
}

impl ScalarAliasInventory {
    pub(in crate::tsnormalize) fn register(
        &mut self,
        aliases: &[crate::check::type_projection::RetainedScalarAlias],
    ) {
        for alias in aliases {
            if self
                .expected_references
                .insert((alias.reference.start, alias.reference.end), alias.clone())
                .is_some_and(|old| old != *alias)
            {
                self.repeated_references.insert(alias.reference);
            }
            if self
                .expected_declarations
                .insert(alias.declaration, alias.clone())
                .is_some_and(|old| !same_declaration(&old, alias))
            {
                self.repeated_declarations.insert(alias.declaration);
            }
            if let ScalarDependencyKind::Alias {
                paired_value: Some(value),
                ..
            } = alias.kind
            {
                self.paired_bindings.entry(value).or_insert(None);
                self.paired_bindings
                    .entry(alias.declaration)
                    .or_insert(None);
            }
        }
    }

    pub(in crate::tsnormalize) fn reference(
        &mut self,
        identifier: &IdentifierReference<'_>,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) {
        let site = SourceSpan {
            start: identifier.span.start,
            end: identifier.span.end,
        };
        let Some(expected) = self.expected_references.get(&(site.start, site.end)) else {
            return;
        };
        let valid = Self::reference_matches(identifier, expected, scoping, checked);
        if !valid || !self.valid_references.insert(site) {
            self.repeated_references.insert(site);
        } else if let Some(symbol) = identifier
            .reference_id
            .get()
            .and_then(|r| scoping.get_reference(r).symbol_id())
        {
            self.resolved_references.insert(site, symbol);
        }
    }

    fn reference_matches(
        identifier: &IdentifierReference<'_>,
        expected: &RetainedScalarAlias,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) -> bool {
        use typeudon_frontend_registration::site::Site as CheckedSite;
        let Some(reference) = identifier
            .reference_id
            .get()
            .filter(|r| r.index() < scoping.references_len())
        else {
            return false;
        };
        let resolved = scoping.get_reference(reference);
        let Some(symbol) = resolved
            .symbol_id()
            .filter(|s| s.index() < scoping.symbols_len())
        else {
            return false;
        };
        if resolved.node_id() != identifier.node_id.get()
            || resolved.node_id() == oxc_syntax::node::NodeId::DUMMY
            || !super::lexical_queries::type_read(resolved.flags())
        {
            return false;
        }
        let span = scoping.symbol_span(symbol);
        match &expected.kind {
            ScalarDependencyKind::Alias {
                paired_value: Some(value),
                ..
            } => {
                let Some(proof) = checked
                    .references
                    .retained_type_value_homes
                    .get(&CheckedSite::of_oxc_ident(identifier))
                else {
                    return false;
                };
                proof.type_binding
                    == CheckedSite::of_oxc_ident_span(Span::new(
                        expected.declaration.start,
                        expected.declaration.end,
                    ))
                    && proof.value_binding
                        == CheckedSite::of_oxc_ident_span(Span::new(value.start, value.end))
                    && scoping.symbol_declarations(symbol).count() == 2
            }
            ScalarDependencyKind::Alias { .. } => {
                type_home_reference(checked, scoping, identifier).is_some()
                    && source_span(span) == expected.declaration
            }
            ScalarDependencyKind::Parameter { .. } | ScalarDependencyKind::Query { .. } => {
                source_span(span) == expected.declaration
                    && scoping.symbol_declarations(symbol).count() == 1
            }
        }
    }

    pub(in crate::tsnormalize) fn binding(
        &mut self,
        name: &BindingIdentifier<'_>,
        scoping: &Scoping,
    ) {
        if let Some(entry) = self.paired_bindings.get_mut(&source_span(name.span)) {
            if let Some(symbol) = name
                .symbol_id
                .get()
                .filter(|s| s.index() < scoping.symbols_len())
                && entry.is_none()
                && !self.repeated_declarations.contains(&source_span(name.span))
            {
                *entry = Some(symbol);
            } else {
                *entry = None;
                self.repeated_declarations.insert(source_span(name.span));
            }
        }
    }

    pub(in crate::tsnormalize) fn application<'a>(
        &mut self,
        reference: &TSTypeReference<'a>,
        allocator: &'a Allocator,
        source: &str,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) {
        let TSTypeName::IdentifierReference(name) = &reference.type_name else {
            return;
        };
        let Some(expected) = self
            .expected_references
            .get(&(name.span.start, name.span.end))
        else {
            return;
        };
        let ScalarDependencyKind::Alias {
            application,
            arguments,
            parameters,
            defaults,
            ..
        } = &expected.kind
        else {
            return;
        };
        let args = reference
            .type_arguments
            .as_ref()
            .map(|a| a.params.as_slice())
            .unwrap_or_default();
        let valid = source_span(reference.span) == *application
            && arguments.len() == parameters.len()
            && arguments.iter().enumerate().all(|(index, &span)| {
                if let Some(arg) = args.get(index) {
                    source_span(arg.span()) == span
                        && self.annotation_matches(allocator, source, span, arg, scoping, checked)
                } else {
                    defaults.get(index).and_then(|entry| *entry) == Some(span)
                }
            });
        if !valid || !self.valid_applications.insert(expected.reference) {
            self.repeated_references.insert(expected.reference);
        }
    }

    pub(in crate::tsnormalize) fn query(
        &mut self,
        query: &TSTypeQuery<'_>,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) {
        let TSTypeQueryExprName::IdentifierReference(name) = &query.expr_name else {
            return;
        };
        let Some(expected) = self
            .expected_references
            .get(&(name.span.start, name.span.end))
        else {
            return;
        };
        let ScalarDependencyKind::Query {
            query: site,
            projection,
            ..
        } = &expected.kind
        else {
            return;
        };
        let valid = source_span(query.span) == *site
            && super::lexical_queries::QueryProjection::prove(query, checked, scoping)
                .is_some_and(|proof| proof.matches_type(projection));
        if !valid || !self.valid_applications.insert(expected.reference) {
            self.repeated_references.insert(expected.reference);
        }
    }

    pub(in crate::tsnormalize) fn value<'a>(
        &mut self,
        value: DependencyValue<'_, 'a>,
        allocator: &'a Allocator,
        source: &str,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) {
        let DependencyValue {
            name,
            node,
            span,
            annotation,
            initializer,
            immutable,
        } = value;
        let site = source_span(name.span);
        let Some(expected) = self.expected_declarations.get(&site) else {
            return;
        };
        let ScalarDependencyKind::Query {
            value,
            initializer: init,
            change_aware_parameter,
            ..
        } = &expected.kind
        else {
            return;
        };
        let valid = (immutable || *change_aware_parameter)
            && source_span(span) == *value
            && name.symbol_id.get().is_some_and(|symbol| {
                symbol.index() < scoping.symbols_len()
                    && node != oxc_syntax::node::NodeId::DUMMY
                    && (!scoping.symbol_is_mutated(symbol) || *change_aware_parameter)
                    && scoping.symbol_declarations(symbol).eq([node])
            })
            && annotation.is_some_and(|a| {
                source_span(a.type_annotation.span()) == expected.annotation
                    && self.annotation_matches(
                        allocator,
                        source,
                        expected.annotation,
                        &a.type_annotation,
                        scoping,
                        checked,
                    )
            })
            && match (initializer, init) {
                (None, None) => true,
                (Some(actual), Some(site)) => {
                    source_span(actual.span()) == *site
                        && expression_matches(allocator, source, *site, actual)
                }
                _ => false,
            };
        if !valid || !self.valid_declarations.insert(site) {
            self.repeated_declarations.insert(site);
        }
    }

    /// A moved type-only declaration may acquire an internal spelling, but
    /// each actual alias occurrence must still refer to the exact checker
    /// source binding. Compare the authored annotation after only these
    /// authenticated lexical renames; all other syntax remains exact.
    pub(in crate::tsnormalize) fn annotation_matches<'a>(
        &self,
        allocator: &'a Allocator,
        source: &str,
        span: SourceSpan,
        actual: &TSType<'a>,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) -> bool {
        if span.start > span.end {
            return false;
        }
        let expected = self
            .expected_references
            .range((span.start, 0)..=(span.end, u32::MAX))
            .filter(|((_, end), _)| *end <= span.end)
            .count();
        if expected == 0 {
            return annotation_matches(allocator, source, span, actual);
        }
        let Some(mut text) = text(source, span).map(str::to_owned) else {
            return false;
        };
        struct Rebound<'s> {
            inventory: &'s ScalarAliasInventory,
            scoping: &'s Scoping,
            checked: &'s CheckedSource,
            source: &'s str,
            seen: HashMap<SourceSpan, String>,
            valid: bool,
        }
        impl<'a> oxc_ast_visit::Visit<'a> for Rebound<'_> {
            fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
                let site = SourceSpan {
                    start: identifier.span.start,
                    end: identifier.span.end,
                };
                if let Some(expected) = self
                    .inventory
                    .expected_references
                    .get(&(site.start, site.end))
                {
                    let permits_rename = matches!(
                        expected.kind,
                        ScalarDependencyKind::Alias {
                            paired_value: None,
                            ..
                        }
                    );
                    self.valid &= (permits_rename
                        || self.source.get(site.start as usize..site.end as usize)
                            == Some(identifier.name.as_str()))
                        && ScalarAliasInventory::reference_matches(
                            identifier,
                            expected,
                            self.scoping,
                            self.checked,
                        )
                        && self
                            .seen
                            .insert(site, identifier.name.to_string())
                            .is_none();
                }
            }
        }
        use oxc_ast_visit::Visit as _;
        let mut rebound = Rebound {
            inventory: self,
            scoping,
            checked,
            source,
            seen: HashMap::default(),
            valid: true,
        };
        rebound.visit_ts_type(actual);
        if !rebound.valid || rebound.seen.len() != expected {
            return false;
        }
        let mut names = rebound.seen.into_iter().collect::<std::vec::Vec<_>>();
        names.sort_by_key(|(site, _)| std::cmp::Reverse(site.start));
        for (site, name) in names {
            if site.start < span.start || site.end > span.end {
                return false;
            }
            let range = (site.start - span.start) as usize..(site.end - span.start) as usize;
            if text.get(range.clone()).is_none() {
                return false;
            }
            text.replace_range(range, &name);
        }
        annotation_text_matches(allocator, &text, actual)
    }

    pub(in crate::tsnormalize) fn declaration<'a>(
        &mut self,
        alias: &TSTypeAliasDeclaration<'a>,
        allocator: &'a Allocator,
        source: &str,
        scoping: &Scoping,
        checked: &CheckedSource,
    ) {
        let site = SourceSpan {
            start: alias.id.span.start,
            end: alias.id.span.end,
        };
        let Some(expected) = self.expected_declarations.get(&site) else {
            return;
        };
        let ScalarDependencyKind::Alias {
            parameters,
            constraints,
            defaults,
            paired_value,
            ..
        } = &expected.kind
        else {
            return;
        };
        let params = alias
            .type_parameters
            .as_ref()
            .map(|p| p.params.as_slice())
            .unwrap_or_default();
        let valid_parameters = params.len() == parameters.len()
            && constraints.len() == parameters.len()
            && defaults.len() == parameters.len()
            && params
                .iter()
                .zip(parameters)
                .zip(constraints)
                .zip(defaults)
                .all(|(((param, &span), expected_constraint), expected_default)| {
            let binding = source_span(param.name.span);
            let constraint = param.constraint.as_ref().map(|c| source_span(c.span()));
            let default = param.default.as_ref().map(|c| source_span(c.span()));
            let valid = source_span(param.span) == span
                && constraint == *expected_constraint
                && default == *expected_default
               && !param.r#in && !param.out && !param.r#const && param.name.symbol_id.get().is_some_and(|symbol|
                  symbol.index() < scoping.symbols_len() && scoping.symbol_declarations(symbol).eq([param.node_id.get()]));
            if let Some(parameter) = self.expected_declarations.get(&binding) {
                let exact = valid && parameter.annotation == span
                    && matches!(parameter.kind, ScalarDependencyKind::Parameter { owner } if owner == site);
                if !exact || !self.valid_declarations.insert(binding) { self.repeated_declarations.insert(binding); }
            }
            valid
        });
        let span = alias.type_annotation.span();
        let valid = !alias.declare
            && valid_parameters
            && source_span(span) == expected.annotation
            && alias.id.symbol_id.get().is_some_and(|symbol| {
                if symbol.index() >= scoping.symbols_len()
                    || alias.node_id.get() == oxc_syntax::node::NodeId::DUMMY
                {
                    return false;
                }
                let decl = scoping
                    .symbol_declarations(symbol)
                    .collect::<std::vec::Vec<_>>();
                decl.contains(&alias.node_id.get())
                    && decl.len() == if paired_value.is_some() { 2 } else { 1 }
            })
            && self.annotation_matches(
                allocator,
                source,
                expected.annotation,
                &alias.type_annotation,
                scoping,
                checked,
            );
        if !valid || !self.valid_declarations.insert(site) {
            self.repeated_declarations.insert(site);
        }
    }

    pub(in crate::tsnormalize) fn authenticates(
        &self,
        aliases: &[crate::check::type_projection::RetainedScalarAlias],
    ) -> bool {
        aliases.iter().all(|alias| {
            self.valid_references.contains(&alias.reference)
                && !self.repeated_references.contains(&alias.reference)
                && self.valid_declarations.contains(&alias.declaration)
                && !self.repeated_declarations.contains(&alias.declaration)
                && match alias.kind {
                    ScalarDependencyKind::Parameter { .. } => true,
                    ScalarDependencyKind::Alias { paired_value, .. } => {
                        self.valid_applications.contains(&alias.reference)
                            && paired_value.is_none_or(|value| {
                                self.resolved_references.get(&alias.reference).is_some_and(
                                    |&symbol| {
                                        same_type_value_symbol(
                                            symbol,
                                            self.paired_bindings
                                                .get(&alias.declaration)
                                                .copied()
                                                .flatten(),
                                            self.paired_bindings.get(&value).copied().flatten(),
                                        )
                                    },
                                )
                            })
                    }
                    ScalarDependencyKind::Query { .. } => {
                        self.valid_applications.contains(&alias.reference)
                    }
                }
        })
    }
}

fn source_span(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

fn same_declaration(a: &RetainedScalarAlias, b: &RetainedScalarAlias) -> bool {
    a.declaration == b.declaration
        && a.annotation == b.annotation
        && match (&a.kind, &b.kind) {
            (
                ScalarDependencyKind::Alias {
                    parameters: a,
                    constraints: ac,
                    defaults: ad,
                    paired_value: av,
                    ..
                },
                ScalarDependencyKind::Alias {
                    parameters: b,
                    constraints: bc,
                    defaults: bd,
                    paired_value: bv,
                    ..
                },
            ) => a == b && ac == bc && ad == bd && av == bv,
            (
                ScalarDependencyKind::Query {
                    value: a,
                    initializer: ai,
                    change_aware_parameter: ac,
                    projection: ap,
                    ..
                },
                ScalarDependencyKind::Query {
                    value: b,
                    initializer: bi,
                    change_aware_parameter: bc,
                    projection: bp,
                    ..
                },
            ) => a == b && ai == bi && ac == bc && ap == bp,
            (
                ScalarDependencyKind::Parameter { owner: a },
                ScalarDependencyKind::Parameter { owner: b },
            ) => a == b,
            _ => false,
        }
}
