//! Retained type-only queries of a local whose stored representation changes.
//! A query is never a runtime read. Its type aliases and all their uses must
//! lead only to complete annotations of declarations that change with it.
use super::registration::SymbolAt as _;
use super::type_projection::{ClosureStorageQuery, ClosureStorageTypeAlias};
use super::*;
mod generics;

pub struct Proof {
    pub footprint: ClosureStorageQuery,
    pub bindings: HashSet<P<Node>>,
    pub site: P<Node>,
}

/// The queried declaration and the inventory its query is followed through.
pub struct Queried<'a> {
    pub source: &'a str,
    pub type_aliases: &'a source::LocalBindingUseMap,
    pub declaration: P<Node>,
    pub name: SourceSpan,
    pub home: P<Node>,
}

/// `annotation` gives the written type of a declaration that holds the same
/// representation, and none for one that the query's type cannot follow.
pub fn prove(
    checker: &mut Checker,
    queried: &Queried<'_>,
    operand: P<Node>,
    mut annotation: impl FnMut(P<Node>) -> Option<SourceSpan>,
) -> Option<Proof> {
    let &Queried {
        source,
        type_aliases,
        declaration,
        name: binding,
        home,
    } = queried;
    let symbol = registration::use_symbol(checker, operand)?;
    let (query, _) =
        lexical_type_homes::source_query(operand, symbol, |value| value == declaration)?;
    let declared = element_types::symbol_type(checker, symbol);
    if query.as_type_query_node().expr_name != operand
        || !query.type_arguments().is_empty()
        || element_types::type_at(checker, query) != checker.get_non_nullable_type(declared)
    {
        return None;
    }

    let expected = element_types::type_at(checker, query);
    let mut proof = Proof {
        footprint: ClosureStorageQuery {
            query: mixed_reads::span(query, source)?,
            operand: mixed_reads::span(operand, source)?,
            binding,
            aliases: Vec::new(),
            annotations: Vec::new(),
            argument_uses: Vec::new(),
        },
        bindings: HashSet::default(),
        site: operand,
    };
    let mut pending = vec![query];
    let mut seen = HashSet::default();
    while let Some(source_ty) = pending.pop() {
        let ty = lexical_type_homes::outer_type(source_ty);
        if !seen.insert(ty) || seen.len() > 64 {
            return None;
        }
        let parent = ty.parent()?;
        if parent.type_node() == Some(ty) && parent.kind() != Kind::TypeAliasDeclaration {
            proof.footprint.annotations.push(annotation(parent)?);
            proof.bindings.insert(parent);
            continue;
        }
        // An argument must not join unrelated storage components. Defer its
        // consumer until the complete component and reaching roots are known.
        if parent.kind() == Kind::TypeReference && parent.type_arguments().contains(&ty) {
            proof
                .footprint
                .argument_uses
                .push(mixed_reads::span(ty, source)?);
            continue;
        }
        let (ty, conditional) = if parent.kind() == Kind::ConditionalType {
            let proof = generics::conditional(checker, source, parent, ty, expected)?;
            (parent, Some(Box::new(proof)))
        } else {
            (ty, None)
        };
        let parent = ty.parent()?;
        if parent.kind() != Kind::TypeAliasDeclaration
            || parent.type_node() != Some(ty)
            || value_flow::enclosing_function(parent) != Some(home)
        {
            return None;
        }
        let name = parent.name()?;
        let symbol = checker.symbol_at(name)?;
        if lexical_type_homes::source_type_only(symbol, |_| true) != Some(parent) {
            return None;
        }
        let parameters =
            generics::parameters(checker, source, parent, source_ty, conditional.as_deref())?;
        let uses = type_aliases.get(&parent).map_or(&[][..], Vec::as_slice);
        if conditional.is_some() && uses.is_empty() {
            return None;
        }
        let mut references = Vec::new();
        let mut instantiations = Vec::new();
        for &reference in uses {
            let referent = reference.parent()?;
            if referent.kind() != Kind::TypeReference
                || referent.as_type_reference_node().type_name() != reference
                || value_flow::enclosing_function(reference) != Some(home)
            {
                return None;
            }
            let name = mixed_reads::span(reference, source)?;
            if !parameters.is_empty() {
                instantiations.push(generics::instantiation(
                    checker,
                    source,
                    referent,
                    name,
                    &parameters,
                    expected,
                    conditional.as_deref(),
                )?);
            } else if !referent.type_arguments().is_empty() {
                return None;
            }
            references.push(name);
            pending.push(referent);
        }
        references.sort_by_key(|site| (site.start, site.end));
        proof.footprint.aliases.push(ClosureStorageTypeAlias {
            declaration: mixed_reads::span(name, source)?,
            type_node: mixed_reads::span(ty, source)?,
            references,
            parameters,
            instantiations,
            conditional,
        });
    }
    proof
        .footprint
        .aliases
        .sort_by_key(|alias| (alias.declaration.start, alias.declaration.end));
    proof
        .footprint
        .annotations
        .sort_by_key(|site| (site.start, site.end));
    Some(proof)
}
