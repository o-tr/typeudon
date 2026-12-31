//! Consume one source array-storage receipt in the actual retained tree. A
//! numeric tag and a generated closure class share the same store/alias proof.
use super::*;
use crate::check::{
    SourceSpan,
    type_projection::{CallableArrayStorage, CallableArrayStore, ClosureStorageBinding},
};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;

struct Inventory<'a> {
    scoping: &'a Scoping,
    bindings: HashMap<SourceSpan, Option<Binding>>,
    references: HashMap<SymbolId, std::vec::Vec<SourceSpan>>,
    rebinds: HashMap<SymbolId, std::vec::Vec<(SourceSpan, SourceSpan)>>,
    allocations: HashMap<SourceSpan, usize>,
    stores: HashMap<CallableArrayStore, usize>,
    reads: HashMap<SourceSpan, usize>,
    callbacks: HashMap<(SourceSpan, SourceSpan), usize>,
    creations: HashMap<SourceSpan, Option<String>>,
}

#[derive(Clone, Copy)]
struct Binding {
    symbol: SymbolId,
    annotation: Option<SourceSpan>,
    initializer: SourceSpan,
}

pub(super) fn span(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

impl<'a> Inventory<'a> {
    fn new(scoping: &'a Scoping) -> Self {
        Self {
            scoping,
            bindings: HashMap::default(),
            references: HashMap::default(),
            rebinds: HashMap::default(),
            allocations: HashMap::default(),
            stores: HashMap::default(),
            reads: HashMap::default(),
            callbacks: HashMap::default(),
            creations: HashMap::default(),
        }
    }

    fn retains_binding(
        &self,
        declaration: SourceSpan,
        annotation: Option<SourceSpan>,
        initializer: SourceSpan,
        references: &[SourceSpan],
        rebinds: &[(SourceSpan, SourceSpan)],
    ) -> bool {
        let Some(Some(current)) = self.bindings.get(&declaration) else {
            return false;
        };
        current.annotation == annotation
            && current.initializer == initializer
            && self
                .scoping
                .get_resolved_references(current.symbol)
                .filter(|reference| reference.is_write())
                .count()
                == rebinds.len()
            && self
                .rebinds
                .get(&current.symbol)
                .map_or(&[][..], |writes| writes.as_slice())
                == rebinds
            && self
                .references
                .get(&current.symbol)
                .map(|values| values.as_slice())
                == Some(references)
    }

    fn authenticates(&self, proof: &CallableArrayStorage) -> bool {
        proof.bindings.iter().all(|binding| {
            self.retains_binding(
                binding.declaration,
                binding.annotation,
                binding.initializer,
                &binding.references,
                &binding.rebinds,
            )
        }) && proof.element_bindings.iter().all(|binding| {
            self.retains_binding(
                binding.declaration,
                Some(binding.annotation.annotation),
                binding.initializer,
                &binding.references,
                &[],
            )
        }) && proof
            .allocations
            .iter()
            .all(|allocation| self.allocations.get(allocation) == Some(&1))
            && proof
                .stores
                .iter()
                .all(|store| self.stores.get(store) == Some(&1))
            && proof
                .reads
                .iter()
                .all(|read| self.reads.get(read) == Some(&1))
            && proof
                .callbacks
                .iter()
                .all(|callback| self.callbacks.get(callback) == Some(&1))
    }
}

impl<'a> Visit<'a> for Inventory<'_> {
    fn visit_variable_declarator(&mut self, node: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &node.id
            && let (Some(symbol), Some(initializer)) = (id.symbol_id.get(), node.init.as_ref())
            && self.scoping.symbol_span(symbol) == id.span
        {
            self.bindings
                .entry(span(id.span))
                .and_modify(|value| *value = None)
                .or_insert(Some(Binding {
                    symbol,
                    annotation: node
                        .type_annotation
                        .as_ref()
                        .map(|ann| span(ann.type_annotation.span())),
                    initializer: span(initializer.without_parentheses().span()),
                }));
        }
        walk::walk_variable_declarator(self, node);
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if let Some(symbol) = id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
        {
            self.references
                .entry(symbol)
                .or_default()
                .push(span(id.span));
        }
    }

    fn visit_array_expression(&mut self, array: &ArrayExpression<'a>) {
        let destination = span(array.span);
        *self.allocations.entry(destination).or_default() += 1;
        for item in &array.elements {
            if let Some(value) = item.as_expression() {
                *self
                    .stores
                    .entry(CallableArrayStore {
                        value: span(value.without_parentheses().span()),
                        destination,
                        argument: None,
                    })
                    .or_default() += 1;
            }
        }
        walk::walk_array_expression(self, array);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        if assignment.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assignment.left
            && let Some(symbol) = id
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
        {
            self.rebinds.entry(symbol).or_default().push((
                span(id.span),
                span(assignment.right.without_parentheses().span()),
            ));
        }
        if assignment.operator == AssignmentOperator::Assign
            && let AssignmentTarget::ComputedMemberExpression(member) = &assignment.left
        {
            *self
                .stores
                .entry(CallableArrayStore {
                    value: span(assignment.right.without_parentheses().span()),
                    destination: span(member.span),
                    argument: None,
                })
                .or_default() += 1;
        }
        walk::walk_assignment_expression(self, assignment);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let destination = span(call.span);
        for (position, arg) in call.arguments.iter().enumerate() {
            let Some(value) = arg.as_expression() else {
                continue;
            };
            *self
                .stores
                .entry(CallableArrayStore {
                    value: span(value.without_parentheses().span()),
                    destination,
                    argument: Some(position),
                })
                .or_default() += 1;
            if position == 0 {
                let parameters = match value.without_parentheses() {
                    Expression::ArrowFunctionExpression(callback) => Some(&callback.params),
                    Expression::FunctionExpression(callback) => Some(&callback.params),
                    _ => None,
                };
                if let Some(parameter) = parameters.and_then(|params| params.items.first())
                    && let BindingPattern::BindingIdentifier(id) = &parameter.pattern
                    && parameter.type_annotation.is_none()
                {
                    *self
                        .callbacks
                        .entry((span(id.span), destination))
                        .or_default() += 1;
                }
            }
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if let Expression::ComputedMemberExpression(member) = expression {
            *self.reads.entry(span(member.span)).or_default() += 1;
        }
        if let Expression::NewExpression(new) = expression
            && let Expression::Identifier(name) = &new.callee
        {
            self.creations
                .entry(span(new.span))
                .and_modify(|slot| *slot = None)
                .or_insert(Some(name.name.to_string()));
        }
        walk::walk_expression(self, expression);
    }
}

/// Authenticate every receipt in one tree census, not once per array.
pub(super) fn verified<'a>(
    program: &Program<'a>,
    scoping: &Scoping,
    proofs: impl IntoIterator<Item = (&'a CallableArrayStorage, &'a [ClosureStorageBinding])>,
    classes: Option<&HashMap<SourceSpan, Option<(usize, &str)>>>,
) -> HashSet<SourceSpan> {
    let mut proofs = proofs.into_iter().peekable();
    if proofs.peek().is_none() {
        return HashSet::default();
    }
    let mut inventory = Inventory::new(scoping);
    inventory.visit_program(program);
    for references in inventory.references.values_mut() {
        references.sort_unstable();
    }
    for writes in inventory.rebinds.values_mut() {
        writes.sort_unstable();
    }
    proofs
        .filter(|(proof, scalars)| {
            inventory.authenticates(proof)
                && scalars.iter().all(|binding| {
                    let Some(initializer) = binding.initializer else {
                        return false;
                    };
                    let references: std::vec::Vec<_> =
                        binding.uses.iter().map(|usage| usage.span).collect();
                    inventory.retains_binding(
                        binding.declaration,
                        binding.annotation,
                        initializer,
                        &references,
                        &[],
                    )
                })
                && classes.is_none_or(|classes| {
                    // The store may retain a scalar reference. Its creation
                    // remains at the proved initializer, never at that read.
                    proof.origins.iter().all(|origin| {
                        let Some(Some((_, expected))) = classes.get(origin) else {
                            return false;
                        };
                        inventory.creations.get(origin).and_then(Option::as_deref)
                            == Some(*expected)
                    })
                })
        })
        .filter_map(|(proof, _)| proof.bindings.first().map(|binding| binding.declaration))
        .collect()
}
