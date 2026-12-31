//! An assigned binding that a function captures has one location. Replace it
//! after the check with an object whose field holds the current value. A
//! function then captures the object like any other immutable binding.
use super::*;
use crate::check::type_projection::PrintableType;
use crate::check::{MethodSignature, ParameterSignature, ReturnKind};
use crate::hir::{ArrayElementKind, FieldId, FunctionId, ShapeId, ValueType};
use oxc_ast::builder::AstBuilder;
use typeudon_frontend_registration::site::{InstancePosition, Site};

mod delayed;
mod entry_types;
mod patterns;
pub(super) use entry_types::{EntryTypes, Retained as RetainedEntryTypes, TaggedFormalCell};

use typeudon_frontend_registration::mutable_cell::{self, CellSites, SLOT};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Cell<'a> {
    name: &'a str,
    shape: ShapeId,
    stored: ValueType,
    field: FieldId,
    constructor: FunctionId,
}

/// One private slot for a deferred capture. The array is a real empty array until
/// its authored initializer completes, never a claimed non-null object placeholder.
#[derive(Clone, Copy)]
struct Deferred<'a> {
    name: &'a str,
    binding: Span,
    element: ArrayElementKind,
}

pub(super) type Properties<'a> = HashMap<SourceOffset, Property<'a>>;

pub(super) struct Property<'a> {
    pub name: Ident<'a>,
    after_super: Option<Span>,
}

impl<'a> Property<'a> {
    pub fn current(&self, ctx: &mut TraverseCtx<'a, ()>) -> Option<Expression<'a>> {
        let property = self.after_super?;
        // The scope was rebuilt after inserting the cell. This is its local
        // binding in the constructor, distinct from the renamed argument.
        let symbol = ctx
            .scoping()
            .get_binding(ctx.current_scope_id(), self.name)
            .expect("a parameter cell is declared in the constructor body");
        let receiver = BoundIdentifier::new(self.name, symbol).create_read_expression(ctx);
        Some(Expression::new_static_member_expression(
            property,
            receiver,
            IdentifierName::new(property, SLOT, ctx),
            false,
            ctx,
        ))
    }
}

struct Cells<'a, 's> {
    properties: Properties<'a>,
    checked: &'s mut CheckedSource,
    bindings: std::collections::BTreeMap<u32, ValueType>,
    projections: HashMap<ValueType, Option<PrintableType>>,
    cells: HashMap<u32, Cell<'a>>,
    late_cells: HashMap<u32, u32>,
    late_holders: HashSet<u32>,
    late_placed: HashSet<u32>,
    deferred_types: std::collections::BTreeMap<u32, ArrayElementKind>,
    deferred_reads: HashMap<typeudon_frontend_registration::site::InstanceSpan, u32>,
    deferred: HashMap<u32, Deferred<'a>>,
    committed: HashSet<u32>,
    routed_reads: HashSet<typeudon_frontend_registration::site::InstanceSpan>,
    unmatched_copy: bool,
    /// The bindings whose cell is a new declaration, a parameter's or a pattern's, by the
    /// written binding.
    parameters: HashMap<u32, SourceOffset>,
    /// Inside the declaration of a pattern, whose cells are not made yet: the local that holds
    /// each of its values.
    unbound: HashMap<u32, Ident<'a>>,
    /// The statements still to be placed that make the cells of patterns.
    held: HashMap<u32, Statement<'a>>,
    classes: std::vec::Vec<Statement<'a>>,
    tagged_formals: HashMap<InstancePosition, TaggedFormalCell>,
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    undefined: impl Fn(&IdentifierReference<'_>) -> bool,
) -> anyhow::Result<(Scoping, Properties<'a>, EntryTypes<'a>)> {
    let scoping = delayed::materialize(program, checked, scoping, undefined)?;
    let late_cells =
        super::local_functions::late_held_cell_placements(allocator, program, &scoping, checked)
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "a late captured cell may be observed before its authored initialization",
                )
            })?;
    let tags = &checked.function_tags;
    let mut bindings = std::collections::BTreeMap::new();
    let mut projections = HashMap::default();
    // One class serves every binding of this stored type. Neither the first
    // capture nor the last one alone can speak for all its constructors.
    for (binding, ty, projection) in tags
        .local_functions
        .values()
        .flat_map(|f| &f.captures)
        .chain(tags.closure_functions.values().flat_map(|f| &f.captures))
        .filter(|capture| capture.cell)
        .map(|capture| {
            (
                capture.declaration.oxc_offset(),
                capture.ty,
                capture.printable.as_ref(),
            )
        })
        .chain(tags.handler_cells.iter().map(|(at, ty)| (at.0, *ty, None)))
    {
        bindings.insert(binding, ty);
        let shared = projections.entry(ty).or_insert_with(|| projection.cloned());
        if shared.as_ref() != projection {
            *shared = shared
                .as_ref()
                .zip(projection)
                .and_then(|(left, right)| left.common_storage_source(right));
        }
    }
    let mut deferred_types = std::collections::BTreeMap::new();
    let mut deferred_reads = HashMap::default();
    for function in tags.closure_functions.values() {
        for capture in function.captures.iter().filter(|capture| capture.deferred) {
            let Some(element) = crate::check::deferred_element(capture.ty) else {
                typeudon_hir::bail_unsupported!(
                    "a deferred capture must retain its checked representation"
                );
            };
            deferred_types.insert(capture.declaration.oxc_offset(), element);
            for read in &capture.reads {
                deferred_reads.insert(*read, capture.declaration.oxc_offset());
            }
        }
    }
    if bindings.is_empty() && tags.local_values.is_empty() && deferred_types.is_empty() {
        return Ok((scoping, Properties::default(), EntryTypes::default()));
    }
    let mut pass = Cells {
        properties: Properties::default(),
        checked,
        bindings,
        projections,
        cells: HashMap::default(),
        late_holders: late_cells.values().copied().collect(),
        late_cells,
        late_placed: HashSet::default(),
        deferred_types,
        deferred_reads,
        deferred: HashMap::default(),
        committed: HashSet::default(),
        routed_reads: HashSet::default(),
        unmatched_copy: false,
        parameters: HashMap::default(),
        unbound: HashMap::default(),
        held: HashMap::default(),
        classes: std::vec::Vec::new(),
        tagged_formals: HashMap::default(),
    };
    traverse_mut(&mut pass, allocator, program, scoping, ());
    typeudon_hir::ensure_supported!(
        !pass.unmatched_copy
            && pass.committed.len() == pass.deferred.len()
            && pass.routed_reads.len() == pass.deferred_reads.len(),
        "the initializer or read of a deferred capture no longer has its checked place"
    );
    typeudon_hir::ensure_supported!(
        pass.late_placed.len() == pass.late_cells.len(),
        "a late captured cell lost its exact owner or initializer placement"
    );
    let tags = &mut pass.checked.function_tags;
    tags.late_held_cells.clear();
    let mut entry_types = EntryTypes::default();
    for capture in tags
        .local_functions
        .values_mut()
        .flat_map(|f| &mut f.captures)
        .chain(
            tags.closure_functions
                .values_mut()
                .flat_map(|f| &mut f.captures),
        )
    {
        let at = capture.declaration.oxc_offset();
        if capture.deferred {
            let cell = pass.deferred[&at];
            capture.ty = ValueType::array(cell.element);
            capture.declaration = typeudon_frontend_registration::site::InstancePosition::from_oxc(
                cell.binding.start,
            );
        } else if let Some(cell) = pass.cells.get(&at) {
            let stored = capture.ty;
            capture.printable = None;
            capture.ty = ValueType::object(cell.shape);
            if let Some(local) = pass.parameters.get(&at) {
                capture.declaration =
                    typeudon_frontend_registration::site::InstancePosition::from_oxc(local.0);
            }
            entry_types.record(
                capture.declaration,
                *cell,
                stored,
                pass.projections.get(&stored),
            );
        }
    }
    entry_types.record_tagged_formals(pass.tagged_formals, &pass.cells, &pass.parameters);
    // A module initializer can call a function that allocates a cell.
    // Initialize the generated classes before any statement of the program runs.
    let at = program
        .body
        .iter()
        .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
        .count();
    program.body.splice(at..at, pass.classes);
    // The new bindings and their uses have no symbols in the checked program.
    let scoping = oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping();
    Ok((scoping, pass.properties, entry_types))
}

impl<'a> Cells<'a, '_> {
    fn fresh(&mut self) -> Span {
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        Span::new(at, at + 1)
    }

    fn deferred_index(
        &mut self,
        cell: Deferred<'a>,
        span: Span,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        Expression::new_computed_member_expression(
            span,
            Expression::new_identifier(self.fresh(), cell.name, ctx),
            Expression::new_numeric_literal(
                self.fresh(),
                0.0,
                None,
                oxc_syntax::number::NumberBase::Decimal,
                ctx,
            ),
            false,
            ctx,
        )
    }

    fn deferred_prelude(
        &mut self,
        cell: Deferred<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Statement<'a> {
        let array = self.fresh();
        self.checked
            .arrays
            .array_types
            .insert(Site::of_oxc_span(array), cell.element);
        self.checked.locals.local_types.insert(
            Site::synthetic(cell.binding.start, cell.binding.end),
            ValueType::array(cell.element),
        );
        let init = Expression::new_array_expression(array, Vec::new_in(ctx), ctx);
        let declarator = VariableDeclarator::new(
            self.fresh(),
            BindingPattern::new_binding_identifier(cell.binding, cell.name, ctx),
            None,
            Some(init),
            false,
            ctx,
        );
        Statement::new_variable_declaration(
            self.fresh(),
            VariableDeclarationKind::Const,
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        )
    }

    fn deferred_commit(
        &mut self,
        cell: Deferred<'a>,
        name: &'a str,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Statement<'a> {
        let span = self.fresh();
        let Expression::ComputedMemberExpression(target) = self.deferred_index(cell, span, ctx)
        else {
            unreachable!("a deferred slot is indexed at zero");
        };
        let store = Expression::new_assignment_expression(
            self.fresh(),
            AssignmentOperator::Assign,
            AssignmentTarget::ComputedMemberExpression(target),
            Expression::new_identifier(self.fresh(), name, ctx),
            ctx,
        );
        Statement::new_expression_statement(self.fresh(), store, ctx)
    }

    /// Allocate the same ordinary shared cell at the proved earlier owner,
    /// retaining every authored initializer at its original statement. Its
    /// neutral value cannot be observed (proved before mutation).
    fn place_late_cells(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if self.late_cells.is_empty() {
            return;
        }
        let binding = |statement: &Statement<'_>| {
            let Statement::VariableDeclaration(declaration) = statement else {
                return None;
            };
            let [declarator] = declaration.declarations.as_slice() else {
                return None;
            };
            let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                return None;
            };
            Some(id.span.start)
        };
        let mut positions = HashMap::default();
        for (index, statement) in statements.iter().enumerate() {
            if let Some(at) = binding(statement)
                && (self.late_cells.contains_key(&at) || self.late_holders.contains(&at))
                && positions.insert(at, index).is_some()
            {
                self.unmatched_copy = true;
            }
        }
        let mut preludes: std::collections::BTreeMap<usize, std::vec::Vec<Statement<'a>>> =
            std::collections::BTreeMap::new();
        for index in 0..statements.len() {
            let Some(at) = binding(&statements[index]) else {
                continue;
            };
            let Some(&holder) = self.late_cells.get(&at) else {
                continue;
            };
            let Some(&before) = positions.get(&holder).filter(|&&before| before < index) else {
                continue;
            };
            let Some(&cell) = self.cells.get(&at) else {
                continue;
            };
            let projection = self.projections.get(&cell.stored).and_then(|p| p.as_ref());
            let Some(initial) =
                super::neutral_literal::UnobservedSlotInitial::for_type(cell.stored)
            else {
                continue;
            };
            let Some(neutral) =
                initial.expression(&AstBuilder::new(ctx.allocator()), self.checked, projection)
            else {
                continue;
            };
            let Statement::VariableDeclaration(mut declaration) = std::mem::replace(
                &mut statements[index],
                Statement::new_empty_statement(SPAN, ctx),
            ) else {
                unreachable!()
            };
            let declarator = &mut declaration.declarations[0];
            let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                unreachable!()
            };
            let name = id.name.as_str();
            let Some(init) = declarator.init.take() else {
                self.unmatched_copy = true;
                continue;
            };
            self.checked
                .locals
                .local_types
                .insert(Site::of_oxc_binding(id), ValueType::object(cell.shape));
            declarator.type_annotation = None;
            declarator.init = Some(self.make(cell, neutral, ctx));
            let site = self.fresh();
            let target = self.field(cell, name, site, ctx);
            let commit = Expression::new_assignment_expression(
                self.fresh(),
                AssignmentOperator::Assign,
                target.into(),
                init,
                ctx,
            );
            statements[index] = Statement::new_expression_statement(self.fresh(), commit, ctx);
            preludes
                .entry(before)
                .or_default()
                .push(Statement::VariableDeclaration(declaration));
            if !self.late_placed.insert(at) {
                self.unmatched_copy = true;
            }
        }
        for (before, prelude) in preludes.into_iter().rev() {
            statements.splice(before..before, prelude);
        }
    }

    fn cell_for(
        &self,
        id: &IdentifierReference<'a>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<Cell<'a>> {
        let symbol = ctx
            .scoping()
            .get_reference(id.reference_id.get()?)
            .symbol_id()?;
        let declared = ctx.scoping().symbol_span(symbol).start;
        if self.unbound.contains_key(&declared) {
            return None;
        }
        self.cells.get(&declared).copied()
    }

    fn make(
        &mut self,
        cell: Cell<'a>,
        init: Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let span = self.fresh();
        self.checked
            .object_facts
            .object_new_shapes
            .insert(InstancePosition::from_oxc(span.start), cell.shape);
        self.checked
            .project_calls
            .constructor_calls
            .insert(Site::of_oxc_new_span(span), cell.constructor);
        Expression::new_new_expression(
            span,
            Expression::new_identifier(self.fresh(), cell.name, ctx),
            None,
            Vec::from_array_in([Argument::from(init)], ctx),
            ctx,
        )
    }

    /// `name = new Cell(name.v)`: the location of a new iteration, from the one before it.
    fn cell_copy(
        &mut self,
        cell: Cell<'a>,
        name: &'a str,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let span = self.fresh();
        let read = self.field(cell, name, span, ctx);
        let made = self.make(cell, read.into(), ctx);
        let target = AssignmentTarget::new_assignment_target_identifier(self.fresh(), name, ctx);
        Expression::new_assignment_expression(
            self.fresh(),
            AssignmentOperator::Assign,
            target,
            made,
            ctx,
        )
    }

    fn field(
        &mut self,
        cell: Cell<'a>,
        name: &'a str,
        span: Span,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> MemberExpression<'a> {
        // Keep narrowing and operand facts at the original use. Only the
        // receiver and the property name belong to the new object.
        let property = self.field_site(cell);
        MemberExpression::new_static_member_expression(
            span,
            Expression::new_identifier(self.fresh(), name, ctx),
            IdentifierName::new(property, SLOT, ctx),
            false,
            ctx,
        )
    }

    fn field_site(&mut self, cell: Cell<'a>) -> Span {
        let property = self.fresh();
        self.checked.object_facts.object_field_references.insert(
            InstancePosition::from_oxc(property.start),
            ObjectFieldTarget {
                shape: cell.shape,
                field: cell.field.0,
            },
        );
        property
    }

    fn parameters(
        &mut self,
        params: &mut FormalParameters<'a>,
        body: Option<&FunctionBody<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Vec<'a, Statement<'a>> {
        let mut prelude = Vec::new_in(ctx);
        for item in &mut params.items {
            let BindingPattern::BindingIdentifier(id) = &mut item.pattern else {
                // No parameter expression reads these: the checker gives no cell to a
                // parameter that one does.
                self.rename(&mut item.pattern, ctx);
                prelude.extend(self.take_cells(&mut item.pattern));
                self.bound(&mut item.pattern);
                continue;
            };
            let Some(&cell) = self.cells.get(&id.span.start) else {
                continue;
            };
            // The parameter still has the signature's type. The cell is a
            // local with the original name, initialized after any defaults.
            let name = id.name;
            let (_, statement) = self.hold(id, cell, ctx);
            // A root constructor stores the initial argument. A derived one
            // snapshots the local after evaluating the arguments of super().
            let site = SourceOffset(id.span.start);
            if self
                .checked
                .object_facts
                .parameter_properties
                .contains_key(&site)
            {
                let after_super = body
                    .filter(|body| class_initializers::after_super(body) != 0)
                    .map(|_| self.field_site(cell));
                self.properties.insert(site, Property { name, after_super });
            }
            prelude.push(statement);
        }
        prelude
    }

    /// One class for each stored type. Every identity the lowering reads
    /// is allocated here, in the same space as the other synthetic sites.
    fn declare(&mut self, ty: ValueType, ctx: &mut TraverseCtx<'a, ()>) -> Cell<'a> {
        let name = ctx.generate_uid_name("cell").as_str();
        let class = self.fresh();
        let key = self.fresh();
        let method = self.fresh();
        let argument = self.fresh();
        let write = self.fresh();
        let value = self.fresh();
        let shape = ShapeId(class.start);
        let field = FieldId(key.start);
        let constructor = FunctionId(method.start);
        let objects = &mut self.checked.object_facts;
        objects.source_object_shapes.insert(shape);
        objects.source_constructed_shapes.insert(shape);
        objects.retained_object_shapes.insert(shape);
        objects.field_types.insert(SourceOffset(key.start), ty);
        self.checked
            .references
            .field_references
            .insert(Site::synthetic(write.start, write.end), field);
        let parameter = ParameterSignature {
            ty,
            stable_reference: false,
            never: false,
        };
        self.checked.project_calls.constructor_signatures.insert(
            SourceOffset(method.start),
            MethodSignature {
                parameters: vec![parameter],
                return_kind: ReturnKind::Void,
                never: false,
            },
        );

        let builder = AstBuilder::new(ctx.allocator());
        let annotation = constructor_annotation(ty, self.projections[&ty].as_ref(), &builder);
        self.classes.push(mutable_cell::declaration(
            &builder,
            name,
            CellSites {
                class,
                field: key,
                constructor: method,
                argument,
                write,
                value,
            },
            None,
            annotation,
        ));
        Cell {
            name,
            shape,
            stored: ty,
            field,
            constructor,
        }
    }
}

impl<'a> Traverse<'a, ()> for Cells<'a, '_> {
    fn enter_program(&mut self, _: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let mut shapes = HashMap::default();
        for (binding, ty) in std::mem::take(&mut self.bindings) {
            let cell = *shapes.entry(ty).or_insert_with(|| self.declare(ty, ctx));
            self.cells.insert(binding, cell);
        }
        for (binding, element) in std::mem::take(&mut self.deferred_types) {
            let name = ctx.generate_uid_name("late_capture").as_str();
            let at = self.fresh();
            self.deferred.insert(
                binding,
                Deferred {
                    name,
                    binding: at,
                    element,
                },
            );
        }
    }

    fn exit_statements(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.place_pattern_cells(statements, ctx);
        self.place_late_cells(statements, ctx);
        let mut position = 0;
        while position < statements.len() {
            let Statement::VariableDeclaration(declaration) = &statements[position] else {
                position += 1;
                continue;
            };
            let [declarator] = declaration.declarations.as_slice() else {
                position += 1;
                continue;
            };
            let BindingPattern::BindingIdentifier(id) = &declarator.id else {
                position += 1;
                continue;
            };
            let Some(&cell) = self.deferred.get(&id.span.start) else {
                position += 1;
                continue;
            };
            if !self.committed.insert(id.span.start) {
                self.unmatched_copy = true;
                position += 1;
                continue;
            }
            let name = id.name.as_str();
            let before = self.deferred_prelude(cell, ctx);
            let after = self.deferred_commit(cell, name, ctx);
            statements.insert(position, before);
            statements.insert(position + 2, after);
            position += 3;
        }
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Expression::Identifier(id) = expression {
            let Some(original) =
                typeudon_frontend_registration::site::InstanceSpan::from_oxc(id.span)
            else {
                return;
            };
            if let Some(&binding) = self.deferred_reads.get(&original)
                && let Some(&cell) = self.deferred.get(&binding)
                && id
                    .reference_id
                    .get()
                    .and_then(|reference| ctx.scoping().get_reference(reference).symbol_id())
                    .is_some_and(|symbol| ctx.scoping().symbol_span(symbol).start == binding)
            {
                if !self.routed_reads.insert(original) {
                    self.unmatched_copy = true;
                }
                self.checked
                    .arrays
                    .late_capture_reads
                    .insert(Site::of_oxc_span(id.span));
                let index = self.deferred_index(cell, id.span, ctx);
                *expression = Expression::new_ts_non_null_expression(SPAN, index, ctx);
            } else if let Some(cell) = self.cell_for(id, ctx) {
                *expression = self.field(cell, id.name.as_str(), id.span, ctx).into();
            }
        }
    }

    fn exit_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        if property.shorthand && matches!(property.value, Expression::StaticMemberExpression(_)) {
            property.shorthand = false;
        }
    }

    fn exit_assignment_target(
        &mut self,
        target: &mut AssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let AssignmentTarget::AssignmentTargetIdentifier(id) = target
            && let Some(cell) = self.cell_for(id, ctx)
        {
            *target = self.field(cell, id.name.as_str(), id.span, ctx).into();
        }
    }

    fn exit_simple_assignment_target(
        &mut self,
        target: &mut SimpleAssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = target
            && let Some(cell) = self.cell_for(id, ctx)
        {
            *target = self.field(cell, id.name.as_str(), id.span, ctx).into();
        }
    }

    fn enter_variable_declarator(
        &mut self,
        declarator: &mut VariableDeclarator<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.rename(&mut declarator.id, ctx);
    }

    fn enter_identifier_reference(
        &mut self,
        id: &mut IdentifierReference<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if self.unbound.is_empty() {
            return;
        }
        let input = id
            .reference_id
            .get()
            .and_then(|reference| ctx.scoping().get_reference(reference).symbol_id())
            .and_then(|symbol| self.unbound.get(&ctx.scoping().symbol_span(symbol).start));
        if let Some(&input) = input {
            id.name = input;
        }
    }

    fn exit_variable_declarator(
        &mut self,
        declarator: &mut VariableDeclarator<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let BindingPattern::BindingIdentifier(id) = &declarator.id else {
            self.bound(&mut declarator.id);
            return;
        };
        let Some(&cell) = self.cells.get(&id.span.start) else {
            return;
        };
        if self.late_cells.contains_key(&id.span.start) {
            return;
        }
        let Some(init) = declarator.init.take() else {
            return;
        };
        self.checked
            .locals
            .local_types
            .insert(Site::of_oxc_binding(id), ValueType::object(cell.shape));
        // The field keeps the written type. The local now holds the cell.
        declarator.type_annotation = None;
        declarator.init = Some(self.make(cell, init, ctx));
    }

    /// The bindings of a `for`-`of` head are new at each iteration, and so are their cells.
    fn exit_for_of_statement(
        &mut self,
        statement: &mut ForOfStatement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let ForStatementLeft::VariableDeclaration(declaration) = &mut statement.left else {
            return;
        };
        let cells: std::vec::Vec<_> = declaration
            .declarations
            .iter_mut()
            .flat_map(|declarator| self.take_cells(&mut declarator.id))
            .collect();
        if cells.is_empty() {
            return;
        }
        // The body keeps a block of its own, which may declare the same names.
        let body = std::mem::replace(
            &mut statement.body,
            Statement::new_empty_statement(SPAN, ctx),
        );
        let mut statements = Vec::new_in(ctx);
        statements.extend(cells);
        statements.push(body);
        statement.body = Statement::new_block_statement(SPAN, statements, ctx);
    }

    fn exit_function(&mut self, function: &mut Function<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(body) = &mut function.body {
            let prelude = self.parameters(&mut function.params, Some(body), ctx);
            if !prelude.is_empty() {
                body.statements.splice(0..0, prelude);
            }
        }
    }

    fn exit_arrow_function_expression(
        &mut self,
        arrow: &mut ArrowFunctionExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let prelude = self.parameters(&mut arrow.params, None, ctx);
        if prelude.is_empty() {
            return;
        }
        let key = typeudon_frontend_registration::site::InstanceSpan::from_oxc(arrow.span);
        let legacy = crate::check::SourceSpan {
            start: arrow.span.start,
            end: arrow.span.end,
        };
        let tags = &self.checked.function_tags;
        let signature = key
            .and_then(|key| {
                tags.closure_functions
                    .get(&key)
                    .map(|closure| &tags.closures[closure.signature].signature)
            })
            .or_else(|| {
                tags.functions
                    .get(&legacy)
                    .map(|(index, _)| &tags.signatures[*index].signature)
            })
            .or_else(|| {
                key.and_then(|key| tags.local_functions.get(&key).map(|local| &local.signature))
            });
        let void = signature.is_some_and(|method| method.return_kind == ReturnKind::Void);
        let original = std::mem::replace(
            &mut arrow.body,
            ArrowFunctionBody::from(Expression::new_null_literal(SPAN, ctx)),
        );
        let mut body = parameters::arrow_body(original, void, ctx);
        body.statements.splice(0..0, prelude);
        arrow.body = ArrowFunctionBody::FunctionBody(body);
    }

    fn exit_statement(&mut self, statement: &mut Statement<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Statement::FunctionDeclaration(function) = statement else {
            return;
        };
        let span = function.span;
        let Some(key) = typeudon_frontend_registration::site::InstanceSpan::from_oxc(span) else {
            return;
        };
        let Some(&ty) = self.checked.function_tags.local_values.get(&key) else {
            return;
        };
        let Some(id) = function.id.take() else {
            return;
        };
        self.checked
            .locals
            .local_types
            .insert(Site::of_oxc_binding(&id), ty);
        function.r#type = FunctionType::FunctionExpression;
        let Statement::FunctionDeclaration(function) =
            std::mem::replace(statement, Statement::new_empty_statement(SPAN, ctx))
        else {
            unreachable!()
        };
        let binding = VariableDeclarator::new(
            span,
            BindingPattern::new_binding_identifier(id.span, id.name, ctx),
            None,
            Some(Expression::FunctionExpression(function)),
            false,
            ctx,
        );
        *statement = Statement::new_variable_declaration(
            span,
            VariableDeclarationKind::Const,
            Vec::from_array_in([binding], ctx),
            false,
            ctx,
        );
    }

    fn exit_for_statement(
        &mut self,
        statement: &mut ForStatement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Some(ForStatementInit::VariableDeclaration(init)) = &mut statement.init else {
            return;
        };
        // Why the cells are declared in the header: a destructured header still in its pattern
        // binds locals that the cells are made from; the destructuring pass splits the pattern
        // ahead of these declarators, so each assignment in the initializer runs once before the
        // per-iteration copies below.
        let declarators = std::mem::replace(&mut init.declarations, Vec::new_in(ctx));
        for mut declarator in declarators {
            let cells = self.take_cells(&mut declarator.id);
            init.declarations.push(declarator);
            for cell in cells {
                let Statement::VariableDeclaration(mut declaration) = cell else {
                    unreachable!("a pattern cell is a declaration")
                };
                init.declarations.extend(declaration.declarations.drain(..));
            }
        }
        // CreatePerIterationEnvironment also runs before the first test, so a function made
        // in the header initializer keeps its own binding while the first iteration has a
        // copy. The loop header initializer runs those copies once, after every declarator.
        let mut initial = Vec::new_in(ctx);
        let mut copies = Vec::new_in(ctx);
        for declaration in &init.declarations {
            let BindingPattern::BindingIdentifier(id) = &declaration.id else {
                continue;
            };
            let Some(&cell) = self.cells.get(&id.span.start) else {
                continue;
            };
            initial.push((cell, self.cell_copy(cell, id.name.as_str(), ctx)));
            copies.push(self.cell_copy(cell, id.name.as_str(), ctx));
        }
        for (cell, copy) in initial {
            let binding = self.fresh();
            let name = ctx.generate_uid_name("copy").as_str();
            self.checked.locals.local_types.insert(
                Site::synthetic(binding.start, binding.end),
                ValueType::object(cell.shape),
            );
            let declarator = VariableDeclarator::new(
                self.fresh(),
                BindingPattern::new_binding_identifier(binding, name, ctx),
                None,
                Some(copy),
                false,
                ctx,
            );
            init.declarations.push(declarator);
        }
        // CreatePerIterationEnvironment runs after the body, even on
        // continue, and before the first operation of the update.
        if !copies.is_empty() {
            copies.extend(statement.update.take());
            statement.update = if copies.len() == 1 {
                copies.pop()
            } else {
                Some(Expression::new_sequence_expression(
                    self.fresh(),
                    copies,
                    ctx,
                ))
            };
        }
    }
}

/// The constructor's existing source projection (or generated scalar carrier)
/// is also the annotation the later cell class authentication must retain.
fn constructor_annotation<'a>(
    ty: ValueType,
    projection: Option<&PrintableType>,
    builder: &AstBuilder<'a>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    match projection {
        Some(projection) => synthesized_functions::exact_type(projection, builder)
            .map(|ty| TSTypeAnnotation::boxed(SPAN, ty, builder)),
        None => synthesized_functions::annotation(
            &ParameterSignature {
                ty,
                stable_reference: false,
                never: false,
            },
            builder,
            None,
        ),
    }
}
