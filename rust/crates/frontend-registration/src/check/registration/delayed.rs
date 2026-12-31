//! The earliest observation of a held function is a call or the handoff to a
//! synchronous callback. An unknown use of any alias invalidates the whole proof.
use super::*;
use crate::check::held_literal::{
    constant_initializer, ordinary_held_literal, ordinary_scalar_domain,
};
use crate::check::initialized::initialized_before;
use crate::check::value_flow::{Sink, running_code, sink};
use crate::site::Site;

fn block_of(declaration: P<Node>) -> Option<P<Node>> {
    let list = declaration.parent()?;
    if !tsrs_ast::is_variable_declaration_list(list)
        || list.as_variable_declaration_list().declarations().nodes() != [declaration]
        || !tsrs_ast::is_identifier(declaration.name()?)
    {
        return None;
    }
    list.parent()
        .filter(|statement| tsrs_ast::is_variable_statement(*statement))?
        .parent()
        .filter(|block| tsrs_ast::is_block(*block))
}

impl Registration<'_> {
    pub(super) fn delayed_scalar(
        &mut self,
        function: P<Node>,
        read: P<Node>,
        declaration: P<Node>,
    ) -> Option<()> {
        let holder = function.parent()?;
        let initializer = constant_initializer(declaration)?;
        if !tsrs_ast::is_arrow_function(function)
            || !super::function_tags::plain_function(function)
            || constant_initializer(holder)? != function
            || block_of(holder)? != block_of(declaration)?
            || !initialized_before(holder, declaration)
            || running_code(read)? != function
            || module_evaluation::module_owned_declaration(declaration)
            || !ordinary_scalar_domain(
                self.checker,
                read,
                &self.project.records,
                self.host.core.udon_int,
            )
        {
            return None;
        }
        let literal = ordinary_held_literal(
            self.checker,
            initializer,
            &self.project.records,
            self.host.core.udon_int,
        )?;
        self.closed_invocations(holder, declaration)?;
        let reference = Site::of_tsrs_ident(self.input.text, read)?;
        let binding = Site::of_tsrs_ident(self.input.text, declaration.name()?)?;
        self.checked.literals.ordinary_scalar_reads.insert(
            reference,
            OrdinaryScalarRead {
                declaration: binding,
                value: OrdinaryScalarSource::Held(literal),
                ordinary_field: false,
            },
        );
        Some(())
    }

    fn closed_invocations(&mut self, holder: P<Node>, declaration: P<Node>) -> Option<()> {
        let home = running_code(declaration)?;
        let uses = self.local_uses.by_declaration(self.checker);
        let mut pending = vec![holder];
        let mut seen = HashSet::default();
        while let Some(binding) = pending.pop() {
            let reads = uses.get(&binding)?;
            if reads.is_empty() || !seen.insert(binding) {
                return None;
            }
            for &read in reads {
                if running_code(read)? != home
                    || !initialized_before(binding, read)
                    || !initialized_before(declaration, read)
                {
                    return None;
                }
                let parent = match sink(read) {
                    Sink::Callee(call) if tsrs_ast::is_call_expression(call) => continue,
                    Sink::Initializes(alias) if constant_initializer(alias) == Some(read) => {
                        block_of(alias)?;
                        pending.push(alias);
                        continue;
                    }
                    Sink::Argument(call) if tsrs_ast::is_call_expression(call) => call,
                    _ => return None,
                };
                let callee = parent.expression()?;
                if parent.arguments().first() != Some(&read) {
                    return None;
                }
                let member = MemberAccess::checked(callee, self.checker)?;
                let signature = self.checker.get_resolved_signature_exported(parent);
                let method = calls::array_callback_method(
                    self.checker,
                    &self.host.library.array_callbacks,
                    &member,
                    signature,
                )?;
                if method == ArrayCallbackMethod::Join {
                    return None;
                }
            }
        }
        Some(())
    }
}
