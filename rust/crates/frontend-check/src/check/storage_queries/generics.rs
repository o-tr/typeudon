//! Exact retained type-only generic alias parameter and instantiation proof.
use super::*;
use crate::check::type_projection::{
    ClosureStorageConditional, ClosureStorageTypeArgument, ClosureStorageTypeDependency,
    ClosureStorageTypeDependencyKind, ClosureStorageTypeInstantiation, ClosureStorageTypeParameter,
};

/// Authenticate the actual checked type at this authored type node. A
/// retained type-only argument does not need a runtime-printable carrier.
/// Do not accept a checker fallback to any as a source type identity.
fn checked_argument(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    crate::check::lexical_type_homes::source_checked_type_node(checker, node)
}

/// A type argument remains authored. Prove its actual checked type and every
/// reference to an alias parameter or independent source type declaration;
/// neither is a runtime representation.
fn argument(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
) -> Option<ClosureStorageTypeArgument> {
    let span = mixed_reads::span(node, source)?;
    let mut dependencies = Vec::new();
    let queries = argument_queries(checker, source, node, &mut dependencies)?;
    dependencies.sort_by_key(|dependency| (dependency.reference.start, dependency.reference.end));
    if dependencies
        .windows(2)
        .any(|pair| pair[0].reference == pair[1].reference)
    {
        return None;
    }
    checked_argument(checker, node)?;
    Some(ClosureStorageTypeArgument {
        span,
        dependencies,
        queries,
    })
}

/// Each individual parameter occurrence must later be consumed by its own
/// exact declaration/reference census, even inside an argument's structure.
fn record_parameter_dependencies(
    allowed: &mut HashMap<SourceSpan, SourceSpan>,
    proof: &ClosureStorageTypeArgument,
) -> Option<()> {
    for dependency in &proof.dependencies {
        if dependency.kind == ClosureStorageTypeDependencyKind::AliasParameter
            && allowed
                .insert(dependency.reference, dependency.binding)
                .is_some()
        {
            return None;
        }
    }
    Some(())
}

pub(super) fn conditional(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
    selected: P<Node>,
    expected: P<Type>,
) -> Option<ClosureStorageConditional> {
    let conditional = node.as_conditional_type_node();
    let check = argument(checker, source, conditional.check_type())?;
    let selector = checked_argument(checker, conditional.check_type())?;
    let root = checked_argument(checker, node)?;
    if !root.flags().intersects(TypeFlags::Conditional) {
        return None;
    }
    let origin = root.as_conditional_type().root()?;
    if !check.queries.is_empty()
        || origin.node() != Some(node)
        || !origin.is_distributive()
        || origin.check_type() != Some(selector)
        || !tsrs_checker::is_distributed_type_parameter(selector)
        || !origin
            .outer_type_parameters()
            .contains(&checker.get_constraint_of_type_parameter_exported(selector)?)
        || !matches!(check.dependencies.as_slice(), [dependency] if dependency.kind == ClosureStorageTypeDependencyKind::AliasParameter)
    {
        return None;
    }
    let independent = |argument: &ClosureStorageTypeArgument| {
        argument.queries.is_empty()
            && argument
                .dependencies
                .iter()
                .all(|d| d.kind == ClosureStorageTypeDependencyKind::TypeHome)
    };
    let extends = argument(checker, source, conditional.extends_type())?;
    if !independent(&extends)
        || origin.extends_type() != Some(checked_argument(checker, conditional.extends_type())?)
    {
        return None;
    }
    let yes = checker.get_true_type_of_conditional_type(root);
    let no = checker.get_false_type_of_conditional_type(root);
    // Structural identity cannot distinguish two separately authored
    // functions with the same signature. Require a unique checker identity.
    let (other, other_type) = match (yes == expected, no == expected) {
        (true, false) if conditional.true_type() == selected => (conditional.false_type(), no),
        (false, true) if conditional.false_type() == selected => (conditional.true_type(), yes),
        _ => return None,
    };
    let alternative = argument(checker, source, other)?;
    if !independent(&alternative) || checked_argument(checker, other)? != other_type {
        return None;
    }
    Some(ClosureStorageConditional {
        check,
        extends,
        alternative,
        selected: mixed_reads::span(selected, source)?,
    })
}

pub(super) fn parameters(
    checker: &mut Checker,
    source: &str,
    alias: P<Node>,
    body: P<Node>,
    conditional: Option<&ClosureStorageConditional>,
) -> Option<Vec<ClosureStorageTypeParameter>> {
    let mut symbols = HashMap::default();
    let mut parameters = Vec::new();
    let mut allowed = HashMap::default();
    for &parameter in alias.type_parameters() {
        if parameter.kind() != Kind::TypeParameter || !parameter.modifier_flags().is_empty() {
            return None;
        }
        let name = parameter.name()?;
        let symbol = checker.symbol_at(name)?;
        if symbol.declarations() != [parameter]
            || symbols.insert(symbol, (parameters.len(), name)).is_some()
        {
            return None;
        }
        let declaration = parameter.as_type_parameter_declaration();
        let constraint = match declaration.constraint() {
            Some(node) => Some(argument(checker, source, node)?),
            None => None,
        };
        let default = match declaration.default_type() {
            Some(node) => Some(argument(checker, source, node)?),
            None => None,
        };
        for proof in constraint.iter().chain(default.iter()) {
            if !proof.queries.is_empty() {
                return None;
            }
            record_parameter_dependencies(&mut allowed, proof)?;
        }
        parameters.push(ClosureStorageTypeParameter {
            declaration: mixed_reads::span(parameter, source)?,
            binding: mixed_reads::span(name, source)?,
            constraint,
            default,
            references: Vec::new(),
        });
    }
    if let Some(conditional) = conditional {
        record_parameter_dependencies(&mut allowed, &conditional.check)?;
    }
    // Other parameter reads belong to an actual retained type argument in
    // the proved alias chain, or a retained constraint/default.
    for &node in body.type_arguments() {
        let proof = argument(checker, source, node)?;
        record_parameter_dependencies(&mut allowed, &proof)?;
    }
    let mut nodes = Vec::new();
    crate::check::collect_nodes(alias, &mut nodes);
    for node in nodes {
        if node.kind() != Kind::Identifier {
            continue;
        }
        let Some(symbol) = checker.symbol_at(node) else {
            continue;
        };
        let Some(&(index, declaration)) = symbols.get(&symbol) else {
            continue;
        };
        if node == declaration {
            continue;
        }
        let reference = node.parent()?;
        if reference.kind() != Kind::TypeReference
            || reference.as_type_reference_node().type_name() != node
            || allowed.remove(&mixed_reads::span(node, source)?) != Some(parameters[index].binding)
        {
            return None;
        }
        parameters[index]
            .references
            .push(mixed_reads::span(node, source)?);
    }
    // A dependency on a parameter owned by another declaration is not closed.
    if !allowed.is_empty() {
        return None;
    }
    for parameter in &mut parameters {
        parameter
            .references
            .sort_by_key(|span| (span.start, span.end));
    }
    Some(parameters)
}

pub(super) fn instantiation(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
    name: SourceSpan,
    parameters: &[ClosureStorageTypeParameter],
    expected: P<Type>,
    conditional: Option<&ClosureStorageConditional>,
) -> Option<ClosureStorageTypeInstantiation> {
    let arguments = node.type_arguments();
    if arguments.len() > parameters.len()
        || parameters[arguments.len()..]
            .iter()
            .any(|parameter| parameter.default.is_none())
    {
        return None;
    }
    // Exact checked instantiated result, not equivalence guessed from
    // unused-looking type parameters.
    let actual = crate::check::element_types::type_at(checker, node);
    let proofs = arguments
        .iter()
        .map(|&node| argument(checker, source, node))
        .collect::<Option<Vec<_>>>()?;
    if let Some(conditional) = conditional {
        let binding = conditional.check.dependencies.first()?.binding;
        let index = parameters.iter().position(|p| p.binding == binding)?;
        // A selector depending on a value query may change after projection.
        let selector = proofs.get(index)?;
        if !selector.queries.is_empty()
            || selector
                .dependencies
                .iter()
                .any(|d| d.kind != ClosureStorageTypeDependencyKind::TypeHome)
        {
            return None;
        }
        let input = checked_argument(checker, *arguments.get(index)?)?;
        // A distributed or deferred selection can lose branch provenance
        // during union reduction, even when the result looks identical.
        if input.flags().intersects(
            TypeFlags::AnyOrUnknown
                | TypeFlags::Never
                | TypeFlags::Union
                | TypeFlags::TypeParameter
                | TypeFlags::Conditional,
        ) || actual != expected
            || checked_argument(checker, node)? != expected
        {
            return None;
        }
    } else if !checker.is_type_identical_to(actual, expected) {
        return None;
    }
    Some(ClosureStorageTypeInstantiation {
        node: mixed_reads::span(node, source)?,
        name,
        arguments: proofs,
    })
}
/// A type-only name may hide a value query, even when its checked type
/// is structurally identical to an unrelated callable. Visit each source
/// declaration once and distinguish a shared dependency from a cycle.
fn argument_queries(
    checker: &mut Checker,
    source: &str,
    argument: P<Node>,
    dependencies: &mut Vec<ClosureStorageTypeDependency>,
) -> Option<Vec<SourceSpan>> {
    use crate::check::{expanding_types, lexical_type_homes};
    let file = tsrs_ast::get_source_file_of_node(argument)?;
    let mut pending = vec![(argument, false)];
    let mut active = HashSet::default();
    let mut complete = HashSet::default();
    let mut queries = HashSet::default();
    while let Some((root, leaving)) = pending.pop() {
        if leaving {
            active.remove(&root);
            complete.insert(root);
            continue;
        }
        if complete.contains(&root) {
            continue;
        }
        if !active.insert(root) {
            return None;
        }
        pending.push((root, true));
        let mut nodes = Vec::new();
        crate::check::collect_nodes(root, &mut nodes);
        for node in nodes {
            if node.kind() == Kind::TypeQuery {
                queries.insert(mixed_reads::span(node, source)?);
                continue;
            }
            if node.kind() == Kind::ImportType {
                return None;
            }
            let Some(name) = expanding_types::reference_name(node) else {
                continue;
            };
            if name.kind() != Kind::Identifier
                || (root == argument && node.kind() != Kind::TypeReference)
            {
                return None;
            }
            let symbol = checker.symbol_at(name)?;
            let (declaration, kind) = if symbol.flags().contains(SymbolFlags::TypeParameter) {
                if root != argument {
                    continue;
                }
                let [parameter] = symbol.declarations() else {
                    return None;
                };
                if parameter.kind() != Kind::TypeParameter
                    || parameter.parent()?.kind() != Kind::TypeAliasDeclaration
                    || !node.type_arguments().is_empty()
                {
                    return None;
                }
                let ty = checked_argument(checker, node)?;
                let declared = checker.get_declared_type_of_symbol_exported(symbol);
                // A distributive check has a distinct parameter whose immediate
                // constraint is the original declaration. Authenticate that edge
                // only on the exact checked selector, never by assignability.
                if tsrs_checker::is_distributed_type_parameter(ty) {
                    let owner = node.parent()?;
                    if node != argument
                        || owner.kind() != Kind::ConditionalType
                        || owner.as_conditional_type_node().check_type() != node
                        || ty.symbol() != Some(symbol)
                        || checker.get_constraint_of_type_parameter_exported(ty) != Some(declared)
                    {
                        return None;
                    }
                } else if ty.flags() != TypeFlags::TypeParameter
                    || !checker.is_type_identical_to(ty, declared)
                {
                    return None;
                }
                (*parameter, ClosureStorageTypeDependencyKind::AliasParameter)
            } else {
                let declaration = lexical_type_homes::source_type_only(symbol, |decl| {
                    tsrs_ast::get_source_file_of_node(decl) == Some(file)
                })?;
                pending.extend(symbol.declarations().iter().map(|&decl| (decl, false)));
                (declaration, ClosureStorageTypeDependencyKind::TypeHome)
            };
            if root == argument {
                dependencies.push(ClosureStorageTypeDependency {
                    reference: mixed_reads::span(name, source)?,
                    binding: mixed_reads::span(declaration.name()?, source)?,
                    kind,
                });
            }
        }
    }
    let mut queries: Vec<_> = queries.into_iter().collect();
    queries.sort_by_key(|site| (site.start, site.end));
    Some(queries)
}
