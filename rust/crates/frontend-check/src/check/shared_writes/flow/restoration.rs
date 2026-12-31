//! Exact overwrite evidence for excluded stores. A forward holder can have several
//! incoming objects, and even one allocation site can run repeatedly. Only immutable
//! copies of the same local, in the same execution of its block, identify one cell.

use super::*;
use crate::check::held_literal::written_literal;
use crate::check::member_writes::plain_properties;
use crate::check::value_flow::{
    HeldObjects, Object, accessed_names, named, order::Order, write_of,
};
use crate::syntax_effects::is_constant_node;
use widening::Exclusion;

impl Flow<'_> {
    pub(super) fn classified_store(
        &mut self,
        written: P<Node>,
        target: Option<P<Node>>,
        place: P<Type>,
    ) -> Option<Exclusion> {
        let reason = self.store_exclusion(written, target, place)?;
        if let Exclusion::MissingRequired(names) = reason {
            return Some(
                if target.is_some_and(|access| self.restoration(access, written, place).is_some()) {
                    Exclusion::RestoredMissingRequired(names)
                } else {
                    Exclusion::MissingRequired(names)
                },
            );
        }
        Some(reason)
    }

    /// A deletion of a required member is discharged only when the same captured receiver's
    /// same member is stored again with a compatible constant value in the same straight-line
    /// block, with no observation between the two writes. The object is then never observable
    /// with the member absent.
    pub(super) fn restored_delete(
        &mut self,
        delete: P<Node>,
        target: P<Node>,
        place: P<Type>,
    ) -> Option<P<Node>> {
        if delete.kind() != Kind::DeleteExpression {
            return None;
        }
        let target = tsrs_ast::skip_parentheses(target);
        if target.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let access = target.as_property_access_expression();
        let write = write_of(target)?;
        if !write.is_direct() || !write.deletes || write.node != delete {
            return None;
        }
        let statement = write
            .node
            .parent()
            .filter(|statement| statement.kind() == Kind::ExpressionStatement)?;
        let name = access.name().text().to_string();
        if crate::check::records::OBJECT_PROTOTYPE_MEMBERS.contains(&name.as_str()) {
            return None;
        }
        let receiver =
            crate::wrappers::skip_outer_expressions(access.expression(), crate::wrappers::TYPED);
        if receiver.kind() != Kind::Identifier {
            return None;
        }
        let binding = named(self.checker, receiver)?;
        let receiver_type = crate::check::declared_types::declared_value(self.checker, receiver)?;
        let receiver_type = self.checker.get_non_nullable_type(receiver_type);
        let property = self
            .checker
            .get_property_of_type_exported(receiver_type, &name)?;
        if !crate::check::delete_optional::plain_data_declarations(property.declarations()) {
            return None;
        }
        self.index();
        let order = &self.index.as_ref()?.order;
        let next = order.next_store(statement, |_| false)?;
        let next = tsrs_ast::skip_parentheses(next);
        if next.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let next_access = next.as_property_access_expression();
        if next_access.name().text() != name {
            return None;
        }
        let next_receiver = crate::wrappers::skip_outer_expressions(
            next_access.expression(),
            crate::wrappers::TYPED,
        );
        if next_receiver.kind() != Kind::Identifier
            || named(self.checker, next_receiver)? != binding
        {
            return None;
        }
        let next_write = write_of(next)?;
        if next_write.reads || next_write.deletes || next_write.in_pattern {
            return None;
        }
        let value = next_write.value?;
        if !is_constant_node(value) {
            return None;
        }
        let stored = self.checker.get_type_at_location(value);
        if !self.takes(place, stored, false) || self.store_exclusion(value, None, place).is_some() {
            return None;
        }
        Some(next)
    }

    fn restoration(
        &mut self,
        target: P<Node>,
        written: P<Node>,
        place: P<Type>,
    ) -> Option<P<Node>> {
        let statement = assignment_statement(target)?;
        let written = tsrs_ast::skip_parentheses(written);
        if written.kind() != Kind::ObjectLiteralExpression || !is_constant_node(written) {
            return None;
        }
        let properties = plain_properties(written)?;
        self.index();
        let order = &self.index.as_ref()?.order;
        let mut cell = Cell {
            checker: self.checker,
            order,
            statement,
        };
        let literal = cell.local_origin(target.expression()?, statement)?;
        let key = cell.cell_key(target)?;
        let mut objects = HeldObjects::default();
        let origins = objects.of(cell.checker, self.nodes, target.expression()?)?;
        if origins.len() != 1 {
            return None;
        }
        match *origins.iter().next()? {
            Object::Array(array) => {
                let index = key.parse::<u32>().ok()?;
                if array != literal || index == u32::MAX || index.to_string() != key {
                    return None;
                }
            }
            Object::Literal(record) => {
                if record != literal
                    || !whole::is_plain_container(cell.checker, record)
                    || !plain_properties(record)?
                        .iter()
                        .any(|(name, _)| name == &key)
                {
                    return None;
                }
            }
            Object::Instance(_)
            | Object::Class(_)
            | Object::Map(_)
            | Object::Function(_)
            | Object::CallbackArray(_) => {
                return None;
            }
        }
        let allocation = objects.allocation(cell.checker, self.nodes, literal)?;
        let stores = &allocation.writes.stored;
        if allocation.writes.unlisted
            || !stores.iter().any(|store| {
                store.target == Some(target) && tsrs_ast::skip_parentheses(store.value) == written
            })
        {
            return None;
        }
        let access = order.next_store(statement, |member| {
            cell.present_scalar(member, allocation, literal, &key, &properties)
                .is_some()
        })?;
        let replacement = stores.iter().find(|store| store.target == Some(access))?;
        if cell.local_origin(access.expression()?, statement)? != literal
            || cell.cell_key(access)? != key
        {
            return None;
        }
        let value = replacement.value;
        let record = cell.local_origin(value, statement)?;
        self.compatible_replacement(value, place, record, &mut objects)
            .then_some(access)
    }

    fn compatible_replacement(
        &mut self,
        value: P<Node>,
        place: P<Type>,
        record: P<Node>,
        objects: &mut HeldObjects,
    ) -> bool {
        if record.kind() != Kind::ObjectLiteralExpression
            || !is_constant_node(record)
            || !whole::is_plain_container(self.checker, record)
            || !plain_properties(record).is_some_and(|properties| {
                properties
                    .iter()
                    .all(|&(_, v)| written_literal(self.checker, v).is_some())
            })
        {
            return false;
        }
        if tsrs_ast::skip_parentheses(value) != record
            && !objects
                .allocation(self.checker, self.nodes, record)
                .is_some_and(|allocation| {
                    !allocation.writes.unlisted
                        && !allocation.writes.any
                        && allocation.writes.names.is_empty()
                })
        {
            return false;
        }
        let actual = self.checker.get_type_at_location(record);
        self.checker.is_type_assignable_to_exported(actual, place)
            && self.store_exclusion(record, None, place).is_none()
            && self.store_exclusion(value, None, place).is_none()
    }
}

struct Cell<'a> {
    checker: &'a mut Checker,
    order: &'a Order,
    statement: P<Node>,
}

impl Cell<'_> {
    // A snapshot of the record itself could outlive the overwrite.
    fn present_scalar(
        &mut self,
        member: P<Node>,
        allocation: &whole::Allocation,
        literal: P<Node>,
        key: &str,
        properties: &[(String, P<Node>)],
    ) -> Option<()> {
        if !tsrs_ast::is_access_expression(member) {
            return None;
        }
        let read = tsrs_ast::skip_parentheses(member.expression()?);
        if !allocation.observations.contains(&read)
            || self.local_origin(read.expression()?, self.statement)? != literal
            || self.cell_key(read)? != key
        {
            return None;
        }
        let name = self.cell_key(member)?;
        let (_, value) = properties.iter().find(|(property, _)| property == &name)?;
        written_literal(self.checker, *value)?;
        Some(())
    }

    fn cell_key(&mut self, access: P<Node>) -> Option<String> {
        if access.kind() == Kind::ElementAccessExpression {
            let key = access.as_element_access_expression().argument_expression();
            let source = self.local_origin(key, self.statement)?;
            written_literal(self.checker, source)?;
        }
        let names = accessed_names(self.checker, access);
        let [name] = names.known_names()? else {
            return None;
        };
        (!crate::check::records::OBJECT_PROTOTYPE_MEMBERS.contains(&name.as_str()))
            .then(|| name.clone())
    }

    fn local_origin(&mut self, mut node: P<Node>, mut before: P<Node>) -> Option<P<Node>> {
        loop {
            node = tsrs_ast::skip_parentheses(node);
            if node.kind() != Kind::Identifier {
                return Some(node);
            }
            let symbol = named(self.checker, node)?;
            let [declaration] = symbol.declarations()[..] else {
                return None;
            };
            if declaration.kind() != Kind::VariableDeclaration
                || !tsrs_ast::is_var_const(declaration)
                || declaration.name()?.kind() != Kind::Identifier
            {
                return None;
            }
            let statement = declaration.parent()?.parent()?;
            if !self.order.precedes(statement, before)? {
                return None;
            }
            node = declaration.initializer()?;
            before = statement;
        }
    }
}

fn assignment_statement(access: P<Node>) -> Option<P<Node>> {
    let write = write_of(access)?;
    let statement = write.node.parent()?;
    (write.is_direct()
        && !write.reads
        && write.value.is_some()
        && statement.kind() == Kind::ExpressionStatement)
        .then_some(statement)
}
