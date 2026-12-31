//! A tagged template, rewritten to the call Node makes of its tag.
//!
//! `` tag`a${x}b` `` calls `tag` with the array of cooked strings and then the substitutions, so
//! it is `tag(template, x)` with `const template = ["a", "b"]` declared once at the module level.
//! Why the array is hoisted: Node passes the same frozen array every time a site is evaluated, and
//! a tag can keep it and compare it with the next one, so a fresh array per evaluation would be
//! observable. Why only cooked strings that are plain text: a template with an invalid escape has
//! an `undefined` cooked string and one with a lone surrogate has no UTF-8 spelling, and a string
//! literal cannot say either, so those keep the unsupported-expression diagnostic.
use super::*;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    bindings: &mut Bindings,
) -> Scoping {
    let mut pass = TaggedTemplates {
        bindings,
        sites: std::vec::Vec::new(),
    };
    traverse_mut(&mut pass, allocator, program, scoping, ())
}

struct TaggedTemplates<'s, 'a> {
    bindings: &'s mut Bindings,
    /// The declaration of each rewritten site's constant, in source order.
    sites: std::vec::Vec<Statement<'a>>,
}

/// The cooked strings, or `None` when one is not plain text.
fn cooked(template: &TemplateLiteral<'_>) -> Option<std::vec::Vec<String>> {
    template
        .quasis
        .iter()
        .map(|quasi| {
            quasi
                .value
                .cooked
                .and_then(|text| text.as_str())
                .map(str::to_owned)
        })
        .collect()
}

impl<'a> Traverse<'a, ()> for TaggedTemplates<'_, 'a> {
    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::TaggedTemplateExpression(tagged) = &*expression else {
            return;
        };
        if tagged.type_arguments.is_some() {
            return;
        }
        let Some(strings) = cooked(&tagged.quasi) else {
            return;
        };
        let span = tagged.span;
        let binding = ctx.generate_uid_in_root_scope(
            "template",
            SymbolFlags::BlockScopedVariable | SymbolFlags::ConstVariable,
        );
        let mut elements = Vec::new_in(ctx);
        for text in &strings {
            let text: &'a str = ctx.allocator().alloc_str(text);
            elements.push(ArrayExpressionElement::from(
                Expression::new_string_literal(SPAN, text, None, ctx),
            ));
        }
        let array = Expression::new_array_expression(SPAN, elements, ctx);
        // Why the start of the template and not of the tagged expression: the lowering keys a
        // module's variables by the start of the name, so each declaration needs a start of its
        // own, and a tag that is itself a tagged template starts where the outer one does.
        let name = Span::new(tagged.quasi.span.start, tagged.quasi.span.start);
        let declarator = VariableDeclarator::new(
            SPAN,
            binding.create_spanned_binding_pattern(name, ctx),
            None,
            Some(array),
            false,
            ctx,
        );
        self.sites.push(Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        ));
        self.bindings
            .locals
            .insert(binding.symbol_id, SyntheticBinding::TemplateStrings);
        let Expression::TaggedTemplateExpression(tagged) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!()
        };
        let tagged = tagged.unbox();
        let mut arguments = Vec::with_capacity_in(1 + tagged.quasi.expressions.len(), ctx);
        let read = binding.create_read_expression(ctx);
        if let Expression::Identifier(identifier) = &read
            && let Some(reference) = identifier.reference_id.get()
        {
            self.bindings
                .template_reads
                .insert(reference, SourceOffset(name.start));
        }
        arguments.push(Argument::from(read));
        arguments.extend(tagged.quasi.expressions.into_iter().map(Argument::from));
        *expression =
            Expression::new_call_expression(span, tagged.tag, None, arguments, false, ctx);
    }

    fn exit_program(&mut self, program: &mut Program<'a>, _: &mut TraverseCtx<'a, ()>) {
        let at = program
            .body
            .iter()
            .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
            .count();
        program.body.splice(at..at, self.sites.drain(..));
    }
}
