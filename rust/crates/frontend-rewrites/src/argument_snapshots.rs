//! A strict ordinary function's supplied, read-only argument slots can become immutable
//! entry bindings. The authored call references must all prove the actual slot is supplied:
//! a required TypeScript parameter alone is not a runtime invocation proof.
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{ScopeId, Scoping, SymbolId};
use oxc_span::{GetSpan, Span};
use oxc_syntax::reference::ReferenceId;
use std::collections::{HashMap, HashSet};
use typeudon_frontend_registration::{
    lexical_arguments, shared_parse, spelled_names::SpelledNames, syntax_edits::Edits,
};

#[derive(Default)]
struct Calls {
    supplied: HashMap<ReferenceId, usize>,
}
impl<'a> Visit<'a> for Calls {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !call.optional
            && let Expression::Identifier(id) = call.callee.without_parentheses()
            && let Some(reference) = id.reference_id.get()
            && call
                .arguments
                .iter()
                .all(|arg| !matches!(arg, Argument::SpreadElement(_)))
        {
            self.supplied.insert(reference, call.arguments.len());
        }
        walk::walk_call_expression(self, call);
    }
}

fn supplied_slots(scoping: &Scoping, calls: &Calls, symbol: SymbolId) -> Option<usize> {
    if scoping.symbol_is_mutated(symbol) || scoping.symbol_declarations(symbol).count() != 1 {
        return None;
    }
    let mut minimum = None::<usize>;
    for reference in scoping.get_resolved_reference_ids(symbol) {
        let read = scoping.get_reference(*reference);
        if !read.is_read() || read.is_write() {
            return None;
        }
        let count = *calls.supplied.get(reference)?;
        minimum = Some(minimum.map_or(count, |old| old.min(count)));
    }
    minimum
}

struct Reads<'s> {
    scoping: &'s Scoping,
    owner: ScopeId,
    eligible: usize,
    observed: HashSet<ReferenceId>,
    slots: HashMap<ReferenceId, (usize, Span)>,
}
impl<'a> Visit<'a> for Reads<'_> {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if lexical_arguments::owner(id, self.scoping) == Some(self.owner)
            && let Some(reference) = id.reference_id.get()
        {
            self.observed.insert(reference);
        }
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if !member.optional
            && let Some(read) = lexical_arguments::read(&member.object, self.scoping)
            && read.owner == self.owner
            && !read.member_write_target
            && let Expression::NumericLiteral(literal) = member.expression.without_parentheses()
            && let Some(position) =
                lexical_arguments::supplied_numeric_position(literal.value, self.eligible)
            && let Some(reference) = lexical_arguments::arguments_identifier(&member.object)
                .and_then(|id| id.reference_id.get())
        {
            self.slots.insert(reference, (position, member.span()));
        }
        walk::walk_computed_member_expression(self, member);
    }
    // Calling through a member would also use the implicit arguments object as its receiver;
    // replacing the member by a binding would change that receiver.
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        walk::walk_call_expression(self, call);
        self.reject_callee(&call.callee);
    }
    fn visit_tagged_template_expression(&mut self, tag: &TaggedTemplateExpression<'a>) {
        walk::walk_tagged_template_expression(self, tag);
        self.reject_callee(&tag.tag);
    }
}
impl Reads<'_> {
    fn reject_callee(&mut self, callee: &Expression<'_>) {
        if let Expression::ComputedMemberExpression(member) = callee.get_inner_expression()
            && let Some(reference) = lexical_arguments::arguments_identifier(&member.object)
                .and_then(|id| id.reference_id.get())
        {
            self.slots.remove(&reference);
        }
    }
}

struct Snapshots<'s> {
    scoping: &'s Scoping,
    calls: &'s Calls,
    prefix: &'s str,
    edits: Edits,
}
impl Snapshots<'_> {
    fn plan(&mut self, f: &Function<'_>) -> Option<()> {
        if !f.is_declaration()
            || f.generator
            || f.r#async
            || f.declare
            || f.this_param.is_some()
            || f.type_parameters.is_some()
        {
            return None;
        }
        let symbol = f.id.as_ref()?.symbol_id.get()?;
        if self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id() {
            return None;
        }
        let owner = f.scope_id.get()?;
        if !self.scoping.scope_flags(owner).is_strict_mode() || f.params.rest.is_some() {
            return None;
        }
        let supplied = supplied_slots(self.scoping, self.calls, symbol)?;
        let names = f
            .params
            .items
            .iter()
            .map(|param| {
                if param.initializer.is_some() || param.optional {
                    return None;
                }
                let BindingPattern::BindingIdentifier(id) = &param.pattern else {
                    return None;
                };
                // A var/function redeclaration of a parameter may change its value at entry.
                let sym = id.symbol_id.get()?;
                (self.scoping.symbol_declarations(sym).count() == 1).then_some(id.name.as_str())
            })
            .collect::<Option<Vec<_>>>()?;
        let body = f.body.as_ref()?;
        let mut reads = Reads {
            scoping: self.scoping,
            owner,
            eligible: supplied.min(names.len()),
            observed: HashSet::new(),
            slots: HashMap::new(),
        };
        reads.visit_function_body(body);
        if reads.observed.is_empty()
            || reads.observed.len() != reads.slots.len()
            || !reads.observed.iter().all(|id| reads.slots.contains_key(id))
        {
            return None;
        }
        let mut indices = reads
            .slots
            .values()
            .map(|(index, _)| *index)
            .collect::<Vec<_>>();
        indices.sort_unstable();
        indices.dedup();
        let binding = |index| format!("{}{}_{}", self.prefix, f.span.start, index);
        let mut prologue = String::new();
        for index in indices {
            prologue.push_str(&format!(";const {}={};", binding(index), names[index]));
        }
        let at = body
            .directives
            .last()
            .map_or(body.span.start + 1, |directive| directive.span.end) as usize;
        self.edits.rewrite(at..at, prologue);
        for (index, span) in reads.slots.into_values() {
            self.edits
                .rewrite(span.start as usize..span.end as usize, binding(index));
        }
        Some(())
    }
}
impl<'a> Visit<'a> for Snapshots<'_> {
    fn visit_function(&mut self, f: &Function<'a>, flags: oxc_syntax::scope::ScopeFlags) {
        self.plan(f);
        walk::walk_function(self, f, flags);
    }
}
pub fn rewrite(source: &str) -> Option<String> {
    shared_parse::with(source, |syntax| {
        let syntax = syntax?;
        let scoping = syntax.scoping()?;
        if !lexical_arguments::has_implicit_candidates(scoping) {
            return None;
        }
        let names = SpelledNames::of(&syntax.program);
        // Direct eval can observe the implicit object without a lexical reference.
        if names.spells_any(&["eval"]) {
            return None;
        }
        let prefix = names.fresh_prefix("__tu_arguments_snapshot");
        let mut calls = Calls::default();
        calls.visit_program(&syntax.program);
        let mut snapshots = Snapshots {
            scoping,
            calls: &calls,
            prefix: &prefix,
            edits: Edits::default(),
        };
        snapshots.visit_program(&syntax.program);
        snapshots.edits.apply(source)
    })
}
