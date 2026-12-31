//! One authored lexical source dependency graph for ordinary scalar capture
//! domains. The checker authenticates types and instantiations; the retained
//! consumer must still authenticate the original declarations and occurrences.
use super::*;
use crate::check::type_projection::PrintableType;
use tsrs_checker::TypeAliasOptExt;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RetainedScalarAlias {
    pub reference: SourceSpan,
    pub declaration: SourceSpan,
    pub annotation: SourceSpan,
    pub kind: ScalarDependencyKind,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarDependencyKind {
    Alias {
        application: SourceSpan,
        parameters: Vec<SourceSpan>,
        constraints: Vec<Option<SourceSpan>>,
        defaults: Vec<Option<SourceSpan>>,
        arguments: Vec<SourceSpan>,
        paired_value: Option<SourceSpan>,
    },
    Parameter {
        owner: SourceSpan,
    },
    Query {
        query: SourceSpan,
        value: SourceSpan,
        initializer: Option<SourceSpan>,
        change_aware_parameter: bool,
        projection: Box<PrintableType>,
    },
}

#[derive(Clone, Copy)]
struct Parameter {
    symbol: P<tsrs_ast::Symbol>,
    declaration: P<Node>,
    ty: P<Type>,
    owner: SourceSpan,
}

#[derive(Default)]
struct Application {
    parameters: Vec<Parameter>,
    constraints: Vec<Option<SourceSpan>>,
    defaults: Vec<Option<SourceSpan>>,
    mapper: Option<P<tsrs_checker::TypeMapper>>,
    targets: Vec<P<Type>>,
    arguments: Vec<SourceSpan>,
}

struct Graph<'a> {
    checker: &'a mut Checker,
    source: &'a str,
    file: P<tsrs_ast::SourceFile>,
    assigned: &'a HashSet<P<Node>>,
    active: HashSet<P<Node>>,
    expanded: HashSet<(P<Node>, Vec<P<Type>>)>,
    dependencies: Vec<RetainedScalarAlias>,
    budget: usize,
}

pub fn scalar_annotation_aliases(
    checker: &mut Checker,
    source: &str,
    annotation: P<Node>,
    assigned: &HashSet<P<Node>>,
) -> Option<Vec<RetainedScalarAlias>> {
    let mut graph = Graph {
        checker,
        source,
        file: tsrs_ast::get_source_file_of_node(annotation)?,
        assigned,
        active: HashSet::default(),
        expanded: HashSet::default(),
        dependencies: Vec::new(),
        budget: 128,
    };
    let original = graph.span(annotation)?;
    if original.end.checked_sub(original.start)? > 1024 {
        return None;
    }
    // Preserve the original wide unnamed domain fast path.
    if !has_type_name(annotation, 64)? {
        return Some(Vec::new());
    }
    graph.visit(annotation, &Application::default(), 64)?;
    graph.dependencies.sort();
    graph.dependencies.dedup();
    Some(graph.dependencies)
}

impl Graph<'_> {
    fn span(&self, node: P<Node>) -> Option<SourceSpan> {
        let start = tsrs_scanner::skip_trivia(self.source, node.global_pos()?);
        let end = node.global_end()?;
        self.source.get(start as usize..end as usize)?;
        Some(SourceSpan { start, end })
    }

    fn in_source(&self, node: P<Node>) -> bool {
        tsrs_ast::get_source_file_of_node(node) == Some(self.file)
    }

    fn scalar(&mut self, ty: P<Type>) -> Option<PrintableType> {
        let printable = PrintableType::checked(self.checker, ty)?;
        printable.scalar_domain(true).then_some(printable)
    }

    fn actual_type(&mut self, node: P<Node>, context: &Application) -> Option<P<Type>> {
        let raw = source_checked_type_node(self.checker, node)?;
        Some(self.checker.instantiate_type(raw, context.mapper))
    }

    fn visit(&mut self, node: P<Node>, context: &Application, depth: usize) -> Option<()> {
        self.budget = self.budget.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        // The TS AST owns these grammar nodes. Visit their actual
        // dependency operands, not a list that classifies a source domain.
        if tsrs_ast::is_type_reference_node(node) {
            return self.reference(node, context, depth);
        }
        if tsrs_ast::is_type_query_node(node) {
            return self.query(node, context, depth);
        }
        if tsrs_ast::is_identifier(node) {
            return None;
        }
        let mut children = Vec::new();
        node.for_each_child(&mut |child| {
            children.push(child);
            children.len() > self.budget
        });
        if children.len() > self.budget {
            return None;
        }
        for child in children {
            self.visit(child, context, depth)?;
        }
        Some(())
    }

    fn reference(&mut self, node: P<Node>, context: &Application, depth: usize) -> Option<()> {
        let name = node.as_type_reference_node().type_name();
        if name.kind() != Kind::Identifier {
            return None;
        }
        let symbol = self.checker.get_symbol_at_location_exported(name)?;
        if let Some(parameter) = context.parameters.iter().find(|p| p.symbol == symbol) {
            if !node.type_arguments().is_empty()
                || source_checked_type_node(self.checker, node)? != parameter.ty
            {
                return None;
            }
            self.dependencies.push(RetainedScalarAlias {
                reference: self.span(name)?,
                declaration: self.span(parameter.declaration.name()?)?,
                annotation: self.span(parameter.declaration)?,
                kind: ScalarDependencyKind::Parameter {
                    owner: parameter.owner,
                },
            });
            return Some(());
        }
        let (alias, value) = self.alias_home(symbol)?;
        let declared = self.checker.get_declared_type_of_symbol_exported(symbol);
        let actual = self.actual_type(node, context)?;
        self.scalar(actual)?;
        let rhs = alias.type_node()?;
        let rhs_span = self.span(rhs)?;
        if rhs_span.end.checked_sub(rhs_span.start)? > 1024 || !self.active.insert(alias) {
            return None;
        }
        let application = self.application(node, alias, context, depth)?;
        let expected = self.checker.instantiate_type(declared, application.mapper);
        if !self.checker.is_type_identical_to(actual, expected) {
            return None;
        }
        // A simplification may erase the outer alias metadata; when the
        // checker retains this exact alias, its ordered arguments must agree.
        if actual.alias().symbol() == Some(symbol)
            && actual.alias().type_arguments() != application.targets.as_slice()
        {
            return None;
        }
        if application.mapper.is_none() && actual != declared && context.mapper.is_none() {
            return None;
        }
        self.dependencies.push(RetainedScalarAlias {
            reference: self.span(name)?,
            declaration: self.span(alias.name()?)?,
            annotation: rhs_span,
            kind: ScalarDependencyKind::Alias {
                application: self.span(node)?,
                parameters: application
                    .parameters
                    .iter()
                    .map(|p| self.span(p.declaration))
                    .collect::<Option<Vec<_>>>()?,
                constraints: application.constraints.clone(),
                defaults: application.defaults.clone(),
                arguments: application.arguments.clone(),
                paired_value: match value {
                    Some(value) => Some(self.span(value.name()?)?),
                    None => None,
                },
            },
        });
        if self.expanded.insert((alias, application.targets.clone())) && has_type_name(rhs, 64)? {
            self.visit(rhs, &application, depth)?;
        }
        self.active.remove(&alias);
        Some(())
    }

    fn alias_home(&mut self, symbol: P<tsrs_ast::Symbol>) -> Option<(P<Node>, Option<P<Node>>)> {
        let (alias, value) = if let Some(alias) = source_type_only(symbol, |d| self.in_source(d)) {
            (alias, None)
        } else {
            let (alias, value) = source_type_value_pair(symbol, |d| self.in_source(d))?;
            if self.checker.symbol_at(value.name()?) != Some(symbol)
                || symbol.value_declaration() != Some(value)
                || tsrs_ast::get_enclosing_block_scope_container(alias)
                    != tsrs_ast::get_enclosing_block_scope_container(value)
            {
                return None;
            }
            (alias, Some(value))
        };
        (alias.kind() == Kind::TypeAliasDeclaration
            && self.checker.symbol_at(alias.name()?) == Some(symbol))
        .then_some((alias, value))
    }

    fn application(
        &mut self,
        node: P<Node>,
        alias: P<Node>,
        outer: &Application,
        depth: usize,
    ) -> Option<Application> {
        let source_parameters = alias.type_parameters();
        let args = node.type_arguments();
        if args.len() > source_parameters.len() {
            return None;
        }
        let mut parameters = Vec::new();
        let mut constraints = Vec::new();
        let mut defaults = Vec::new();
        let mut targets = Vec::new();
        let mut arguments = Vec::new();
        let owner = self.span(alias.name()?)?;
        for (index, &parameter) in source_parameters.iter().enumerate() {
            if parameter.kind() != Kind::TypeParameter || !parameter.modifier_flags().is_empty() {
                return None;
            }
            let declaration = parameter.as_type_parameter_declaration();
            let constraint = declaration.constraint().and_then(|node| self.span(node));
            let default = declaration.default_type().and_then(|node| self.span(node));
            constraints.push(constraint);
            defaults.push(default);
            if let Some(constraint) = declaration.constraint() {
                self.visit(constraint, outer, depth)?;
            }
            if let Some(default) = declaration.default_type() {
                if contains_type_query(default) {
                    return None;
                }
                self.visit(default, outer, depth)?;
            }
            if let Some(constraint) = declaration.constraint()
                && contains_type_query(constraint)
            {
                return None;
            }
            let symbol = self.checker.symbol_at(parameter.name()?)?;
            if symbol.declarations() != [parameter] {
                return None;
            }
            let (argument, argument_span) = if let Some(&argument) = args.get(index) {
                (argument, self.span(argument)?)
            } else {
                let default = declaration.default_type()?;
                (default, self.span(default)?)
            };
            let ty = self.checker.get_declared_type_of_symbol_exported(symbol);
            let target = self.actual_type(argument, outer)?;
            self.scalar(target)?;
            self.visit(argument, outer, depth)?;
            if let Some(constraint) = declaration.constraint() {
                let bound = self.actual_type(constraint, outer)?;
                if !self.checker.is_type_assignable_to_exported(target, bound) {
                    return None;
                }
            }
            parameters.push(Parameter {
                symbol,
                declaration: parameter,
                ty,
                owner,
            });
            targets.push(target);
            arguments.push(argument_span);
        }
        for parameter in &source_parameters[args.len()..] {
            parameter.as_type_parameter_declaration().default_type()?;
        }
        let mapper = match parameters.as_slice() {
            [] => None,
            [parameter] => Some(tsrs_checker::new_simple_type_mapper(
                parameter.ty,
                targets[0],
            )),
            _ => Some(tsrs_checker::new_array_type_mapper(
                tsrs_core::alloc_vec(parameters.iter().map(|p| p.ty).collect()),
                tsrs_core::alloc_vec(targets.clone()),
            )),
        };
        Some(Application {
            parameters,
            constraints,
            defaults,
            mapper,
            targets,
            arguments,
        })
    }

    fn query(&mut self, node: P<Node>, context: &Application, depth: usize) -> Option<()> {
        let operand = node.as_type_query_node().expr_name;
        if operand.kind() != Kind::Identifier || !node.type_arguments().is_empty() {
            return None;
        }
        let symbol = super::super::registration::use_symbol(self.checker, operand)?;
        let (query, value) = source_query(operand, symbol, |d| self.in_source(d))?;
        if query != node
            || symbol.declarations() != [value]
            || symbol.value_declaration() != Some(value)
            || self.checker.symbol_at(value.name()?) != Some(symbol)
            || super::super::value_flow::enclosing_function(query)
                != super::super::value_flow::enclosing_function(value)
        {
            return None;
        }
        let change_aware_parameter =
            source_change_aware_parameter(self.checker, value, query, self.assigned);
        let initializer =
            if source_required_parameter(value, self.assigned) || change_aware_parameter {
                None
            } else if source_immutable_local(value, self.assigned) {
                Some(self.span(value.initializer()?)?)
            } else {
                return None;
            };
        let annotation = value.type_node()?;
        let written = source_checked_type_node(self.checker, annotation)?;
        let actual = self.actual_type(query, context)?;
        let declared = super::super::element_types::symbol_type(self.checker, symbol);
        if actual != declared || written != declared {
            return None;
        }
        let projection = self.scalar(actual)?;
        let annotation_span = self.span(annotation)?;
        if annotation_span.end.checked_sub(annotation_span.start)? > 1024
            || !self.active.insert(value)
        {
            return None;
        }
        self.dependencies.push(RetainedScalarAlias {
            reference: self.span(operand)?,
            declaration: self.span(value.name()?)?,
            annotation: annotation_span,
            kind: ScalarDependencyKind::Query {
                query: self.span(query)?,
                value: self.span(value)?,
                initializer,
                change_aware_parameter,
                projection: Box::new(projection),
            },
        });
        if has_type_name(annotation, 64)? {
            self.visit(annotation, &Application::default(), depth)?;
        }
        self.active.remove(&value);
        Some(())
    }
}

fn contains_type_query(node: P<Node>) -> bool {
    if node.kind() == Kind::TypeQuery {
        return true;
    }
    let mut forbidden = false;
    node.for_each_child(&mut |child| {
        forbidden |= contains_type_query(child);
        forbidden
    });
    forbidden
}

fn has_type_name(annotation: P<Node>, depth: usize) -> Option<bool> {
    if depth == 0 {
        return None;
    }
    if annotation.kind() == Kind::Identifier {
        return Some(true);
    }
    let mut found = Some(false);
    annotation.for_each_child(&mut |node| {
        found = found
            .zip(has_type_name(node, depth - 1))
            .map(|(left, right)| left || right);
        found.is_none()
    });
    found
}
