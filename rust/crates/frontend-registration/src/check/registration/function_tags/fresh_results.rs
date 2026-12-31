//! A selected result is local to one checked invocation. In particular,
//! it cannot close the method's external entrances or erase its effects.
use super::*;
use crate::check::{nominal_behaviours, source, value_methods};
use crate::site::{InstanceSpan, Site};

impl Registration<'_> {
    pub(in crate::check::registration) fn register_fresh_record_calls(&mut self) {
        if self.checked.function_tags.calls.is_empty()
            || crate::site::active_instance_number().is_some()
        {
            return;
        }
        let Some((_, entry)) = nominal_behaviours::selected_entry(
            self.checker,
            &self.input.source_nodes,
            self.host,
            &self.checked.generated,
        ) else {
            return;
        };
        let text = self.input.text;
        for &call in &self.input.registered_nodes {
            if call.kind() != Kind::CallExpression {
                continue;
            }
            let Some((_, span)) = value_methods::function_span(self.checker, text, call) else {
                continue;
            };
            if let Some(&signature) = self.checked.function_tags.calls.get(&span)
                && let Some(result) = self.fresh_result(entry, call, signature)
            {
                self.checked
                    .function_tags
                    .fresh_record_calls
                    .insert(InstanceSpan::authored(span.start, span.end), result);
            }
        }
    }

    fn fresh_result(
        &mut self,
        entry: P<Node>,
        call: P<Node>,
        signature: usize,
    ) -> Option<FreshRecordCall> {
        let text = self.input.text;
        let selection = tsrs_ast::skip_parentheses(call.expression()?);
        let field = MemberAccess::checked(selection, self.checker)?;
        let factory = tsrs_ast::skip_parentheses(field.expression());
        if factory.kind() != Kind::CallExpression
            || in_optional_chain(factory)
            || source::is_in_generic(call)
            || field
                .symbol(self.checker)?
                .flags()
                .intersects(tsrs_ast::SymbolFlags::Optional)
        {
            return None;
        }
        let declaration = field.single_declaration(self.checker)?;
        if !self.input.source_set().contains(&declaration) || source::is_in_generic(declaration) {
            return None;
        }
        let site = Site::of_tsrs_call(text, factory)?;
        let method = *self.checked.project_calls.method_calls.get(&site)?;
        let member = MemberAccess::checked(factory.expression()?, self.checker)?;
        let class = nominal_behaviours::lexical_instance(member.expression())?;
        if class != entry {
            return None;
        }
        let nodes = &self.input.source_nodes;
        let body = self
            .calls
            .instance_method(self.checker, nodes, factory, &[class])?;
        if body.kind() != Kind::MethodDeclaration
            || body.parent() != Some(class)
            || !self.input.source_set().contains(&body)
            || source::is_in_generic(body)
            || !body.decorators().is_empty()
            || !body.type_parameters().is_empty()
            || method.0
                != crate::site::checker_offset(
                    super::super::calls::method_offset(text, body.name()?)?.0,
                )
        {
            return None;
        }
        let (allocation, producer) = self.input.return_inventory().fresh_record_field(
            self.checker,
            body,
            &field.name_text(),
        )?;
        if !crate::check::shared_writes::flow::whole::receiverless_value(
            self.checker,
            nodes,
            &mut self.invocation_names,
            producer,
        ) {
            return None;
        }
        let (_, origin) = value_methods::function_span(self.checker, text, producer)?;
        let target = self
            .checked
            .function_tags
            .registered_target(signature, origin)?;
        let at = |node| {
            let span = crate::check::mixed_reads::span(node, text)?;
            Some(InstanceSpan::authored(span.start, span.end))
        };
        Some(FreshRecordCall {
            method,
            owner: at(class.name()?)?,
            declaration: at(declaration)?,
            factory: at(factory)?,
            allocation: at(allocation)?,
            selection: at(selection)?,
            producer: InstanceSpan::authored(origin.start, origin.end),
            target,
        })
    }
}
