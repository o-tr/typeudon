//! A tagged formal may be renamed to an argument and held by an actual cell.
//! Keep the cell object and its scalar payload distinct through the common
//! retained lift-entry census.
use super::super::capture_transport::{CaptureOrigins, RetainedEntries};
use super::super::closure_cells::{RetainedEntryTypes, TaggedFormalCell};
use super::super::lexical_identity::{LexicalDeclaration, resolved_read};
use super::*;
use crate::check::{ObjectFieldTarget, TaggedInputOrigin};
use oxc_allocator::{Address, UnstableAddress};
use oxc_syntax::reference::ReferenceId;
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan, Site};

#[derive(Clone, Copy)]
struct Member {
    span: InstanceSpan,
    symbol: SymbolId,
    reference: ReferenceId,
    target: ObjectFieldTarget,
}

#[derive(Clone, Copy)]
struct ArgumentRead {
    address: Address,
    call: Address,
    ordinal: usize,
    symbol: SymbolId,
    reference: ReferenceId,
}

pub(super) struct Cells<'s> {
    retained: &'s RetainedEntryTypes,
    checked: &'s CheckedSource,
    scoping: &'s Scoping,
    origins: &'s CaptureOrigins,
    by_binding: HashMap<InstancePosition, TaggedFormalCell>,
    pub(super) sources: HashMap<Address, (InstancePosition, SymbolId)>,
    roots: HashMap<InstancePosition, Option<Address>>,
    members: std::vec::Vec<Member>,
    writes: std::vec::Vec<(Member, InstanceSpan)>,
    write_targets: HashSet<ReferenceId>,
    arguments: std::vec::Vec<ArgumentRead>,
}

pub(super) struct Verified {
    pub(super) blocked: HashSet<InstancePosition>,
    pub(super) values: std::vec::Vec<(InstanceSpan, InstancePosition)>,
    pub(super) stores: std::vec::Vec<(InstanceSpan, InstancePosition)>,
}

impl<'s> Cells<'s> {
    pub(super) fn new(
        retained: &'s RetainedEntryTypes,
        checked: &'s CheckedSource,
        scoping: &'s Scoping,
        origins: &'s CaptureOrigins,
    ) -> Self {
        Self {
            retained,
            checked,
            scoping,
            origins,
            by_binding: retained
                .tagged_formals
                .values()
                .map(|route| (route.binding, *route))
                .collect(),
            sources: HashMap::default(),
            roots: HashMap::default(),
            members: std::vec::Vec::new(),
            writes: std::vec::Vec::new(),
            write_targets: HashSet::default(),
            arguments: std::vec::Vec::new(),
        }
    }

    pub(super) fn formal(&self, key: InstancePosition) -> bool {
        self.retained.tagged_formals.contains_key(&key)
    }

    pub(super) fn declaration(&mut self, node: &VariableDeclarator<'_>, scope: Option<ScopeId>) {
        if self.by_binding.is_empty() {
            return;
        }
        let BindingPattern::BindingIdentifier(id) = &node.id else {
            return;
        };
        let Some(route) = self
            .by_binding
            .get(&InstancePosition::from_oxc(id.span.start))
            .copied()
        else {
            return;
        };
        let actual = scope.and_then(|scope| self.allocation(node, id, route, scope));
        self.roots
            .entry(route.source)
            .and_modify(|old| *old = None)
            .or_insert(actual.map(|(address, _)| address));
        if let Some((address, symbol)) = actual {
            self.sources.insert(address, (route.source, symbol));
        }
    }

    fn allocation(
        &self,
        node: &VariableDeclarator<'_>,
        id: &BindingIdentifier<'_>,
        route: TaggedFormalCell,
        scope: ScopeId,
    ) -> Option<(Address, SymbolId)> {
        let declaration = LexicalDeclaration::of_const(
            node,
            VariableDeclarationKind::Const,
            scope,
            self.scoping,
        )?;
        let Expression::NewExpression(new) = node.init.as_ref()? else {
            return None;
        };
        if new.span != route.allocation
            || self
                .checked
                .object_facts
                .object_new_shapes
                .get(&InstancePosition::from_oxc(new.span.start))
                != Some(&route.shape)
            || self
                .checked
                .project_calls
                .constructor_calls
                .get(&Site::of_oxc_new_span(new.span))
                != Some(&route.constructor)
        {
            return None;
        }
        let Expression::Identifier(callee) = &new.callee else {
            return None;
        };
        let class = resolved_read(callee, callee.reference_id.get()?, scope, self.scoping)?;
        if self.scoping.symbol_span(class.symbol).start != route.shape.0
            || self
                .scoping
                .get_binding(self.scoping.root_scope_id(), callee.name)
                != Some(class.symbol)
        {
            return None;
        }
        let [argument] = new.arguments.as_slice() else {
            return None;
        };
        let Expression::Identifier(input) = argument.as_expression()? else {
            return None;
        };
        let source = resolved_read(input, input.reference_id.get()?, scope, self.scoping)?;
        (self.scoping.get_resolved_reference_ids(source.symbol) == [input.reference_id.get()?]
            && input.span == route.input
            && InstancePosition::from_oxc(self.scoping.symbol_span(source.symbol).start)
                == route.source)
            .then_some((id.unstable_address(), declaration.symbol))
    }

    fn member_at(
        &self,
        member: &StaticMemberExpression<'_>,
        scope: Option<ScopeId>,
    ) -> Option<Member> {
        if self.by_binding.is_empty() {
            return None;
        }
        let target = *self
            .checked
            .object_facts
            .object_field_references
            .get(&InstancePosition::from_oxc(member.property.span.start))?;
        let constructor = self.retained.tag_constructors.get(&target.shape)?;
        if constructor.field.0 != target.field
            || constructor.field_name != member.property.name.as_str()
        {
            return None;
        }
        let Expression::Identifier(receiver) = member.object.without_parentheses() else {
            return None;
        };
        let reference = receiver.reference_id.get()?;
        let actual = resolved_read(receiver, reference, scope?, self.scoping)?;
        Some(Member {
            span: InstanceSpan::from_oxc(member.span)?,
            symbol: actual.symbol,
            reference,
            target,
        })
    }

    pub(super) fn member(&mut self, member: &StaticMemberExpression<'_>, scope: Option<ScopeId>) {
        if let Some(actual) = self.member_at(member, scope) {
            self.members.push(actual);
        }
    }

    pub(super) fn assignment(
        &mut self,
        assignment: &AssignmentExpression<'_>,
        scope: Option<ScopeId>,
    ) {
        let AssignmentTarget::StaticMemberExpression(member) = &assignment.left else {
            return;
        };
        if let Some(actual) = self.member_at(member, scope)
            && assignment.operator == AssignmentOperator::Assign
            && let Some(rhs) = InstanceSpan::from_oxc(assignment.right.without_parentheses().span())
        {
            self.writes.push((actual, rhs));
        }
    }

    pub(super) fn write_target(
        &mut self,
        member: &StaticMemberExpression<'_>,
        scope: Option<ScopeId>,
    ) {
        if let Some(actual) = self.member_at(member, scope) {
            self.write_targets.insert(actual.reference);
        }
    }

    pub(super) fn call(&mut self, call: &CallExpression<'_>, scope: Option<ScopeId>) {
        if self.by_binding.is_empty() || !self.origins.calls.contains_key(&call.unstable_address())
        {
            return;
        }
        let Some(scope) = scope else {
            return;
        };
        for (ordinal, argument) in call.arguments.iter().enumerate() {
            let Some(Expression::Identifier(read)) = argument
                .as_expression()
                .map(Expression::without_parentheses)
            else {
                continue;
            };
            if !self
                .origins
                .arguments
                .contains_key(&read.unstable_address())
            {
                continue;
            }
            let Some(reference) = read.reference_id.get() else {
                continue;
            };
            if let Some(actual) = resolved_read(read, reference, scope, self.scoping) {
                self.arguments.push(ArgumentRead {
                    address: read.unstable_address(),
                    call: call.unstable_address(),
                    ordinal,
                    symbol: actual.symbol,
                    reference,
                });
            }
        }
    }

    pub(super) fn verify(&self, origins: &CaptureOrigins, captures: &RetainedEntries) -> Verified {
        let mut result = Verified {
            blocked: HashSet::default(),
            values: std::vec::Vec::new(),
            stores: std::vec::Vec::new(),
        };
        if self.by_binding.is_empty() {
            return result;
        }
        let mut symbols = HashMap::default();
        for (&key, route) in &self.retained.tagged_formals {
            let Some(Some(address)) = self.roots.get(&key) else {
                result.blocked.insert(key);
                continue;
            };
            let (_, symbol) = self.sources[address];
            symbols.insert(symbol, (key, *address, *route));
        }
        for (&symbol, parameter) in &captures.parameters {
            if let Some(&(key, _)) = self.sources.get(&parameter.origin.declaration) {
                symbols.insert(
                    symbol,
                    (
                        key,
                        parameter.origin.declaration,
                        self.retained.tagged_formals[&key],
                    ),
                );
            }
        }
        let mut allowed = HashSet::default();
        for member in &self.members {
            if let Some(&(key, _, route)) = symbols.get(&member.symbol)
                && member.target.shape == route.shape
                && member.target.field == route.field.0
            {
                allowed.insert(member.reference);
                result.values.push((member.span, key));
            }
        }
        let mut stores = HashMap::<_, usize>::default();
        let mut written = HashSet::default();
        for (member, rhs) in &self.writes {
            if let Some(&(key, _, route)) = symbols.get(&member.symbol)
                && member.target.shape == route.shape
                && member.target.field == route.field.0
            {
                written.insert(member.reference);
                *stores.entry(key).or_default() += 1;
                result.stores.push((*rhs, key));
            }
        }
        allowed.retain(|reference| {
            !self.write_targets.contains(reference) || written.contains(reference)
        });
        let entries: HashSet<_> = captures
            .parameters
            .values()
            .map(|p| (p.origin.declaration, p.origin.function, p.origin.ordinal))
            .collect();
        for read in &self.arguments {
            let Some(&(_, address, _)) = symbols.get(&read.symbol) else {
                continue;
            };
            if origins.arguments.get(&read.address) == Some(&Some(address))
                && let Some(Some(function)) = origins.calls.get(&read.call)
                && entries.contains(&(address, *function, read.ordinal))
            {
                allowed.insert(read.reference);
            }
        }
        for (&symbol, &(key, _, _)) in &symbols {
            if self
                .scoping
                .get_resolved_reference_ids(symbol)
                .iter()
                .any(|reference| !allowed.contains(reference))
            {
                result.blocked.insert(key);
            }
        }
        for &key in self.retained.tagged_formals.keys() {
            let expected = self.checked.function_tags.tagged_bindings[&key]
                .inputs
                .iter()
                .filter(|input| input.origin == TaggedInputOrigin::Assignment)
                .count();
            if stores.get(&key).copied().unwrap_or_default() != expected {
                result.blocked.insert(key);
            }
        }
        result.blocked.extend(
            captures
                .blocked
                .iter()
                .filter_map(|address| self.sources.get(address).map(|&(key, _)| key)),
        );
        result
    }
}
