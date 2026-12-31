//! Exact per-binding allocation origins in a proved statement sequence.
//! The shared statement order resolves each alias at its reaching writes,
//! not at every write to the undirected closed component.
use super::*;
use crate::check::value_flow::order::{Order, direct_member};

struct Reaching<'a> {
    order: Order,
    members: HashSet<P<Node>>,
    uses: &'a HashMap<P<Node>, Uses>,
    origins: HashMap<(P<Node>, usize), HashSet<SourceSpan>>,
}

impl Reaching<'_> {
    fn at(&mut self, binding: P<Node>, site: P<Node>, depth: usize) -> Option<HashSet<SourceSpan>> {
        if !self.members.contains(&binding) || depth > 64 {
            return None;
        }
        let writes = &self.uses.get(&binding)?.writes;
        let targets = writes
            .iter()
            .map(|write| Some((write.statement?, write.target)))
            .collect::<Option<Vec<_>>>()?;
        let mut origins = HashSet::default();
        for index in self
            .order
            .reaching_writes(tsrs_ast::skip_parentheses(site), &targets)?
        {
            origins.extend(self.write(binding, index, depth)?);
        }
        Some(origins)
    }

    fn write(
        &mut self,
        binding: P<Node>,
        index: usize,
        depth: usize,
    ) -> Option<HashSet<SourceSpan>> {
        if let Some(origin) = self.origins.get(&(binding, index)) {
            return Some(origin.clone());
        }
        let write = *self.uses.get(&binding)?.writes.get(index)?;
        let origin = match write.input {
            StoredValue::Origin(origin) => HashSet::from_iter([origin]),
            StoredValue::Alias(source) => self.at(source, write.site, depth + 1)?,
            StoredValue::Absent | StoredValue::ClosedOrigins => return None,
        };
        self.origins.insert((binding, index), origin.clone());
        Some(origin)
    }
}

pub(super) fn prove(
    source: &str,
    members: &[P<Node>],
    bindings: &HashMap<P<Node>, Binding>,
    uses: &HashMap<P<Node>, Uses>,
) -> Option<ClosureStorageOrdered> {
    if members.len() > 64 {
        return None;
    }
    let block = direct_member(*members.first()?)?.parent()?;
    let mut reaching = Reaching {
        order: Order::default(),
        members: members.iter().copied().collect(),
        uses,
        origins: HashMap::default(),
    };
    reaching.order.block(block);
    let mut sites = Vec::new();
    let mut direct = true;
    for member in members {
        let written = &uses.get(member)?.writes;
        if direct_member(*member)?.parent()? != block {
            return None;
        }
        for write in written {
            let statement = write.statement?;
            let envelope = reaching.order.envelope(statement)?;
            direct &= envelope == statement;
            sites.push(envelope);
        }
        sites.extend(uses[member].query_sites.iter().map(|(_, query)| *query));
    }
    if sites.len() > 512 {
        return None;
    }
    let statements = reaching
        .order
        .sequence(block, sites)?
        .iter()
        .map(|statement| mixed_reads::span(*statement, source))
        .collect::<Option<Vec<_>>>()?;
    let mut binding_origins = Vec::new();
    let mut query_origins = Vec::new();
    for &member in members {
        let binding = bindings.get(&member)?;
        let written = uses.get(&member)?;
        let mut origins = HashSet::default();
        for (index, write) in written.writes.iter().enumerate() {
            // The binding retains its checked absence members. An absence
            // reaching any alias read or query still fails in Reaching::write.
            if !matches!(write.input, StoredValue::Absent) {
                origins.extend(reaching.write(member, index, 0)?);
            }
        }
        // Introducing an annotation on inferred storage still requires the
        // direct sequence established for that separate proof.
        let materialize = origins.len() > 1 && binding.printable.annotation.is_none();
        if origins.is_empty() || materialize && (!direct || !binding.inferred_exact) {
            return None;
        }
        binding_origins.push(ClosureStorageBindingOrigins {
            declaration: binding.printable.declaration,
            origins: sorted(origins),
            materialize,
        });
        for &(query, site) in &written.query_sites {
            query_origins.push((query, sorted(reaching.at(member, site, 0)?)));
        }
    }
    binding_origins.sort_by_key(|row| (row.declaration.start, row.declaration.end));
    query_origins.sort_by_key(|(query, _)| (query.start, query.end));
    Some(ClosureStorageOrdered {
        statements,
        binding_origins,
        query_origins,
    })
}
