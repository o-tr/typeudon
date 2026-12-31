//! A binding of a destructuring pattern that needs a cell. The pattern keeps binding a local,
//! renamed, and the cell is made from it once the pattern has bound it.
use super::*;
use oxc_span::GetSpan;

/// The names a pattern binds, in the order it binds them.
pub(super) fn visit<'a>(
    pattern: &mut BindingPattern<'a>,
    visitor: &mut impl FnMut(&mut BindingIdentifier<'a>),
) {
    match pattern {
        BindingPattern::BindingIdentifier(id) => visitor(id),
        BindingPattern::AssignmentPattern(default) => visit(&mut default.left, visitor),
        BindingPattern::ObjectPattern(object) => {
            for property in &mut object.properties {
                visit(&mut property.value, visitor);
                // The key still names the field; the value is now another name.
                property.shorthand = false;
            }
            if let Some(rest) = &mut object.rest {
                visit(&mut rest.argument, visitor);
            }
        }
        BindingPattern::ArrayPattern(array) => {
            for element in array.elements.iter_mut().flatten() {
                visit(element, visitor);
            }
            if let Some(rest) = &mut array.rest {
                visit(&mut rest.argument, visitor);
            }
        }
    }
}

impl<'a> Cells<'a, '_> {
    /// Renames each binding of `pattern` that needs a cell and records the statement that makes
    /// the cell, by the binding.
    pub(super) fn rename(
        &mut self,
        pattern: &mut BindingPattern<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if matches!(pattern, BindingPattern::BindingIdentifier(_)) || self.cells.is_empty() {
            return;
        }
        visit(pattern, &mut |id| {
            let Some(&cell) = self.cells.get(&id.span.start) else {
                return;
            };
            let (input, statement) = self.hold(id, cell, ctx);
            self.unbound.insert(id.span.start, input);
            self.held.insert(id.span.start, statement);
        });
    }

    /// Ends the reads of `pattern`'s own locals. Why not all of them: a function in a default of
    /// an outer pattern ends its parameter patterns while the outer one is still binding.
    pub(super) fn bound(&mut self, pattern: &mut BindingPattern<'a>) {
        if !self.unbound.is_empty() {
            visit(pattern, &mut |id| {
                self.unbound.remove(&id.span.start);
            });
        }
    }

    /// The statements that make the cells of `pattern`, whose bindings have their values now.
    pub(super) fn take_cells(
        &mut self,
        pattern: &mut BindingPattern<'a>,
    ) -> std::vec::Vec<Statement<'a>> {
        let mut statements = std::vec::Vec::new();
        if !self.held.is_empty() && !matches!(pattern, BindingPattern::BindingIdentifier(_)) {
            visit(pattern, &mut |id| {
                statements.extend(self.held.remove(&id.span.start));
            });
        }
        statements
    }

    /// Places the cells of a pattern behind the declarator that bound it. Why each declarator
    /// becomes its own statement: a later one may read the binding.
    pub(super) fn place_pattern_cells(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if self.held.is_empty() {
            return;
        }
        let original = std::mem::replace(statements, Vec::new_in(ctx));
        for statement in original {
            let Statement::VariableDeclaration(mut declaration) = statement else {
                statements.push(statement);
                continue;
            };
            let cells: std::vec::Vec<_> = declaration
                .declarations
                .iter_mut()
                .map(|declarator| self.take_cells(&mut declarator.id))
                .collect();
            if cells.iter().all(std::vec::Vec::is_empty) {
                statements.push(Statement::VariableDeclaration(declaration));
                continue;
            }
            let declarators = std::mem::replace(&mut declaration.declarations, Vec::new_in(ctx));
            for (declarator, cells) in declarators.into_iter().zip(cells) {
                statements.push(Statement::new_variable_declaration(
                    declarator.span,
                    declaration.kind,
                    Vec::from_array_in([declarator], ctx),
                    false,
                    ctx,
                ));
                statements.extend(cells);
            }
        }
    }

    /// Gives `id` a new name and returns it with `const name = new Cell(newName)`.
    pub(super) fn hold(
        &mut self,
        id: &mut BindingIdentifier<'a>,
        cell: Cell<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> (Ident<'a>, Statement<'a>) {
        let name = std::mem::replace(&mut id.name, ctx.generate_uid_name("input"));
        let input = self.fresh();
        let init = Expression::new_identifier(input, id.name, ctx);
        let value = self.make(cell, init, ctx);
        let binding = self.fresh();
        let source = InstancePosition::from_oxc(id.span.start);
        if self
            .checked
            .function_tags
            .tagged_bindings
            .get(&source)
            .is_some_and(|proof| proof.argument_position.is_some())
            && cell.stored == ValueType::plain(crate::hir::ScalarKind::Number)
        {
            self.tagged_formals.insert(
                source,
                TaggedFormalCell {
                    source,
                    binding: InstancePosition::from_oxc(binding.start),
                    allocation: value.span(),
                    input,
                    shape: cell.shape,
                    field: cell.field,
                    constructor: cell.constructor,
                },
            );
        }
        self.parameters
            .insert(id.span.start, SourceOffset(binding.start));
        self.cells.insert(binding.start, cell);
        self.checked.locals.local_types.insert(
            Site::synthetic(binding.start, binding.end),
            ValueType::object(cell.shape),
        );
        // The lift planner must see this binding initialized before
        // every call in the body. Its identifier has a fresh site.
        let declarator = VariableDeclarator::new(
            id.span,
            BindingPattern::new_binding_identifier(binding, name, ctx),
            None,
            Some(value),
            false,
            ctx,
        );
        let statement = Statement::new_variable_declaration(
            self.fresh(),
            VariableDeclarationKind::Const,
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        );
        (id.name, statement)
    }
}
