use super::called_body::CalledBodies;
use super::*;
use std::cell::RefCell;

/// A callable-wide layout contract, independent of callers and reachability.
pub struct ReturnCarriers<'a> {
    records: &'a records::Records,
    modules: &'a [P<Node>],
    nodes: &'a [P<Node>],
    calls: RefCell<CalledBodies>,
    udon_int: Option<P<Type>>,
    returns: HashMap<P<Node>, ShapeId>,
}

impl<'a> ReturnCarriers<'a> {
    pub fn analyze(
        checker: &mut Checker,
        declarations: impl Iterator<Item = P<Node>>,
        records: &'a records::Records,
        modules: &'a [P<Node>],
        nodes: &'a [P<Node>],
        udon_int: Option<P<Type>>,
    ) -> Self {
        let mut result = Self {
            records,
            modules,
            nodes,
            calls: RefCell::default(),
            udon_int,
            returns: HashMap::default(),
        };
        let candidates: Vec<_> = declarations
            .filter_map(|declaration| {
                let body = declaration.body()?;
                let signature = checker.get_signature_from_declaration_exported(declaration);
                let ty = checker.get_return_type_of_signature_exported(signature);
                if ty.flags() != TypeFlags::Union {
                    return None;
                }
                let members: Option<HashSet<_>> = ty
                    .types()
                    .iter()
                    .map(|member| records.shape(checker, *member, udon_int))
                    .collect();
                let members = members?;
                if members.len() < 2 {
                    return None;
                }
                let mut returns = Vec::new();
                tsrs_ast::for_each_return_statement(body, |statement| {
                    returns.push(statement.expression());
                    false
                });
                (!returns.is_empty()).then_some((declaration, members, returns))
            })
            .collect();
        // Forwarding wrappers become available only after every return's callee
        // is established. An unresolved recursive cycle cannot seed itself.
        loop {
            let mut changed = false;
            for (declaration, members, returns) in &candidates {
                if result.returns.contains_key(declaration) {
                    continue;
                }
                let shapes: Option<HashSet<_>> = returns
                    .iter()
                    .map(|expression| result.expression(checker, (*expression)?))
                    .collect();
                if let Some(shapes) = shapes
                    && shapes.len() == 1
                    && let Some(shape) = shapes.into_iter().next()
                    && members.contains(&shape)
                {
                    result.returns.insert(*declaration, shape);
                    changed = true;
                }
            }
            if !changed {
                return result;
            }
        }
    }

    pub fn callable(&self, declaration: P<Node>) -> Option<ValueType> {
        self.returns
            .get(&declaration)
            .copied()
            .map(ValueType::object)
    }

    pub fn expression(&self, checker: &mut Checker, expression: P<Node>) -> Option<ShapeId> {
        self.resolve(checker, expression, &mut HashSet::default())
    }

    fn resolve(
        &self,
        checker: &mut Checker,
        expression: P<Node>,
        visiting: &mut HashSet<P<Node>>,
    ) -> Option<ShapeId> {
        if !visiting.insert(expression) {
            return None;
        }
        let ty = crate::check::element_types::type_at(checker, expression);
        if let Some(shape) = self.records.shape(checker, ty, self.udon_int) {
            return Some(shape);
        }
        match expression.kind() {
            Kind::CallExpression => {
                let body = self
                    .calls
                    .borrow_mut()
                    .of(checker, self.nodes, expression)?;
                self.returns.get(&body).copied()
            }
            Kind::Identifier => {
                let symbol = checker.get_symbol_at_location_exported(expression)?;
                let [declaration] = symbol.declarations() else {
                    return None;
                };
                if declaration.kind() != Kind::VariableDeclaration
                    || !tsrs_ast::is_var_const(*declaration)
                    || self.modules.contains(declaration)
                    || declaration.name()?.kind() != Kind::Identifier
                {
                    return None;
                }
                self.resolve(checker, declaration.initializer()?, visiting)
            }
            Kind::ParenthesizedExpression => {
                self.resolve(checker, expression.expression()?, visiting)
            }
            _ => None,
        }
    }
}
