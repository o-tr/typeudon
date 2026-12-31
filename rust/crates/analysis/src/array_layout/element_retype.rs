//! Gives every place of a qualifying family the element kind that names its backing.
//!
//! The kind is part of the type of the places (binding, parameter, return) and of the allocations,
//! so a descriptor, a copy of it and an argument that passes it all agree on the backing by
//! construction. Why the whole program is rewritten and not a table consulted by the backend: a
//! use the table misses reads an Int32 backing as a Double one, which only the VM notices, while
//! a type that differs is refused when the program is emitted.
use crate::escape::components::LayoutComponents;
use crate::hir::{
    visit_mut::{self, VisitMut},
    *,
};
use crate::integer_ranges::array_families::{
    Analysis as ElementFamilies,
    collect::{bigint_array, number_array},
};
use typeudon_hir::{HashMap, HashSet};

fn int32_array() -> ValueType {
    ValueType::array(ArrayElementKind::Int32Number)
}

fn int64_array() -> ValueType {
    ValueType::array(ArrayElementKind::Int64BigInt)
}

/// The type of an array of arrays of Numbers with the rows in an Int32 backing, keeping what else
/// the type says (that it may be `null`, say).
fn int32_rows(ty: ValueType) -> Option<ValueType> {
    let Some(PayloadKind::Array(element)) = ty.payload else {
        return None;
    };
    Some(ValueType {
        payload: Some(PayloadKind::Array(element.int32_rows()?)),
        ..ty
    })
}

struct SparseNullable {
    components: LayoutComponents,
    selected: HashSet<u32>,
}

impl SparseNullable {
    fn includes(&self, component: Option<&u32>) -> bool {
        component.is_some_and(|id| self.selected.contains(id))
    }
}

/// Representation compatibility across copies is not alias identity. Keep
/// the actual components separate, and select only complete connected groups
/// of the same nullable kind that have an actual sized, unfilled seed.
#[derive(Default)]
struct CopyCarriers {
    kinds: HashMap<u32, ScalarKind>,
    blocked: HashSet<u32>,
    edges: HashMap<u32, Vec<u32>>,
}
impl CopyCarriers {
    fn record(&mut self, id: u32, kind: ScalarKind) {
        if self.kinds.insert(id, kind).is_some_and(|old| old != kind) {
            self.blocked.insert(id);
        }
    }
    fn connect(&mut self, copy: &super::CopyStorage, components: &LayoutComponents) {
        let participants = std::iter::once(&copy.result).chain(&copy.inputs);
        let exact = participants
            .clone()
            .map(|id| components.expressions.get(id).copied())
            .collect::<Option<Vec<_>>>();
        let (Some(kind), Some(ids)) = (copy.nullable_kind, exact) else {
            self.blocked
                .extend(participants.filter_map(|id| components.expressions.get(id).copied()));
            return;
        };
        let result = ids[0];
        for id in ids {
            self.record(id, kind);
            if id != result {
                self.edges.entry(result).or_default().push(id);
                self.edges.entry(id).or_default().push(result);
            }
        }
    }
    fn selected(&self, seeds: impl Iterator<Item = u32>) -> HashSet<u32> {
        let mut seen = HashSet::default();
        let mut selected = HashSet::default();
        for seed in seeds {
            if !seen.insert(seed) {
                continue;
            }
            let mut group = vec![seed];
            let mut cursor = 0;
            let mut blocked = false;
            while cursor < group.len() {
                let id = group[cursor];
                cursor += 1;
                blocked |= self.blocked.contains(&id);
                for &next in self.edges.get(&id).into_iter().flatten() {
                    if seen.insert(next) {
                        group.push(next);
                    }
                }
            }
            if !blocked {
                selected.extend(group);
            }
        }
        selected
    }
}

/// Choose the null payload carrier before solving presence. A host, pool or
/// suspended frame can supply a descriptor whose layout this rewrite cannot change.
pub fn nullable_storage(program: &Program) -> Option<Program> {
    let kinds = super::Kinds::new(program);
    let sources = super::Sources::collect(program, &kinds);
    if sources.nullable.is_subset(&sources.filled) {
        return None;
    }
    let components = super::Sources::components(program);
    let mut carriers = CopyCarriers::default();
    carriers.blocked.extend(&components.pooled);
    carriers.blocked.extend(&components.nested);
    // A host allocation or an alias with a different declared write type
    // keeps its original descriptor. Its entire component must agree.
    carriers.blocked.extend(
        sources
            .seeds
            .iter()
            .filter(|id| !sources.nullable.contains(id))
            .chain(&sources.fixed)
            .filter_map(|id| components.expressions.get(id).copied()),
    );
    // A copy is connected to its inputs below instead.
    let copied: HashSet<ExprId> = sources.copies.iter().map(|copy| copy.result).collect();
    carriers.blocked.extend(
        components
            .host_built
            .iter()
            .filter(|(expr, _)| !copied.contains(expr))
            .map(|(_, component)| *component),
    );
    for (&expr, &kind) in &sources.nullable_kinds {
        if let Some(&id) = components.expressions.get(&expr) {
            carriers.record(id, kind);
        }
    }
    for (&id, kind) in components
        .bindings
        .iter()
        .map(|(b, id)| (id, kinds.binding(*b)))
        .chain(
            components
                .fields
                .iter()
                .map(|(f, id)| (id, kinds.field(*f))),
        )
        .chain(components.returns.iter().map(|(f, id)| (id, kinds.ret(*f))))
    {
        if let super::Kind::Array(ArrayElementKind::NullHoles(kind)) = kind {
            carriers.record(id, kind);
        } else {
            carriers.blocked.insert(id);
        }
    }
    for copy in &sources.copies {
        carriers.connect(copy, &components);
    }
    for field in program.fields.iter().filter(|field| field.host_writable()) {
        if let Some(&id) = components.fields.get(&field.identity) {
            carriers.blocked.insert(id);
        }
    }
    let open = crate::call_graph::open_functions_following_new(program);
    for function in program
        .functions
        .values()
        .filter(|f| open.contains(&f.id) || !sources.called.contains(&f.id) || f.is_async)
    {
        carriers.blocked.extend(
            function
                .parameters
                .iter()
                .filter_map(|p| components.bindings.get(&p.binding).copied())
                .chain(components.returns.get(&function.id).copied()),
        );
    }
    let selected = carriers.selected(
        sources
            .nullable
            .difference(&sources.filled)
            .filter_map(|id| components.expressions.get(id).copied()),
    );
    if selected.is_empty() {
        return None;
    }
    let nullable = SparseNullable {
        components,
        selected,
    };
    Some(rewrite(
        program,
        &ElementFamilies::default(),
        Some(&nullable),
    ))
}

struct Retype<'a> {
    nullable: Option<&'a SparseNullable>,
    analysis: &'a ElementFamilies,
}

impl Retype<'_> {
    /// The retyped container, when the rows of the arrays of arrays qualify and the place is one
    /// the model follows.
    fn container(&self, ty: ValueType, followed: bool) -> Option<ValueType> {
        int32_rows(ty).filter(|_| self.analysis.int32_rows && followed)
    }
    /// The type of a place that holds an array of Numbers or of bigints, when its family qualifies.
    /// Why the declared type decides which accessor: each answers for one element kind only.
    fn held(
        &self,
        ty: ValueType,
        int32: bool,
        int64: bool,
        sparse: impl FnOnce(&SparseNullable) -> bool,
    ) -> Option<ValueType> {
        if let Some(PayloadKind::Array(ArrayElementKind::NullHoles(kind))) = ty.payload
            && self.nullable.is_some_and(sparse)
        {
            return Some(ValueType {
                payload: Some(PayloadKind::Array(ArrayElementKind::SparseNullableScalar(
                    kind,
                ))),
                ..ty
            });
        }
        if number_array(ty) && int32 {
            Some(int32_array())
        } else if bigint_array(ty) && int64 {
            Some(int64_array())
        } else {
            None
        }
    }
    fn binding(&self, binding: &mut Binding) {
        let (int32, int64) = (
            self.analysis.binding(binding.id).is_some(),
            self.analysis.int64_binding(binding.id).is_some(),
        );
        if let Some(ty) = self.held(binding.declared, int32, int64, |n| {
            n.includes(n.components.bindings.get(&binding.id))
        }) {
            binding.declared = ty;
        } else if let Some(ty) = self.container(
            binding.declared,
            self.analysis
                .families
                .containers
                .bindings
                .contains(&binding.id),
        ) {
            binding.declared = ty;
        }
    }
    fn block(&self, block: &mut Block) {
        block.bindings.iter_mut().for_each(|b| self.binding(b));
    }
}

impl VisitMut for Retype<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => std::iter::once(body)
                .chain(catch)
                .chain(finalizer)
                .for_each(|block| self.block(block)),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations
                .iter_mut()
                .for_each(|declaration| self.binding(&mut declaration.binding)),
            StmtKind::ForOf { binding, .. } => self.binding(binding.storage_mut()),
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &mut Expr) {
        let family = self.analysis.allocation(expr.id).is_some();
        let big_family = self.analysis.int64_allocation(expr.id).is_some();
        let container = self.analysis.int32_rows
            && self
                .analysis
                .families
                .containers
                .allocations
                .contains(&expr.id);
        match &mut expr.kind {
            ExprKind::Array { element, items }
                if self
                    .nullable
                    .is_some_and(|n| n.includes(n.components.expressions.get(&expr.id))) =>
            {
                if let ArrayElementKind::NullHoles(kind) = *element {
                    let original = *element;
                    *element = ArrayElementKind::SparseNullableScalar(kind);
                    for item in items {
                        match item {
                            ArrayItem::Guarded { kind, .. } => {
                                if *kind == original {
                                    *kind = *element;
                                }
                            }
                            ArrayItem::Element(_) | ArrayItem::Spread(_) => {}
                        }
                    }
                }
            }
            ExprKind::New {
                target: NewTarget::Array(element),
                ..
            } if self
                .nullable
                .is_some_and(|n| n.includes(n.components.expressions.get(&expr.id))) =>
            {
                if let ArrayElementKind::NullHoles(kind) = *element {
                    *element = ArrayElementKind::SparseNullableScalar(kind);
                }
            }
            ExprKind::Array { element, .. }
            | ExprKind::New {
                target: NewTarget::Array(element),
                ..
            } if family => *element = ArrayElementKind::Int32Number,
            ExprKind::Array { element, .. }
            | ExprKind::New {
                target: NewTarget::Array(element),
                ..
            } if big_family => *element = ArrayElementKind::Int64BigInt,
            ExprKind::Array { element, .. }
            | ExprKind::New {
                target: NewTarget::Array(element),
                ..
            } if container => *element = element.int32_rows().unwrap_or(*element),
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    handler.parameters.iter_mut().for_each(|b| self.binding(b));
                    if let PromiseHandlerBody::Block(block) = &mut handler.body {
                        self.block(block);
                    }
                }
            }
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// The program with the places of every qualifying family retyped, or `None` when no family
/// qualifies.
pub fn retyped(families: &ElementFamilies, program: &Program) -> Option<Program> {
    if families.ranges.iter().all(Option::is_none) {
        return None;
    }
    Some(rewrite(program, families, None))
}

fn rewrite(
    program: &Program,
    this: &ElementFamilies,
    nullable: Option<&SparseNullable>,
) -> Program {
    let containers = &this.families.containers;
    let mut program = program.clone();
    let mut retype = Retype {
        analysis: this,
        nullable,
    };
    for function in program.functions.values_mut() {
        for parameter in &mut function.parameters {
            if let Some(ty) = retype.held(
                parameter.ty,
                this.binding(parameter.binding).is_some(),
                this.int64_binding(parameter.binding).is_some(),
                |n| n.includes(n.components.bindings.get(&parameter.binding)),
            ) {
                parameter.ty = ty;
            } else if let Some(ty) = retype.container(
                parameter.ty,
                containers.bindings.contains(&parameter.binding),
            ) {
                parameter.ty = ty;
            }
        }
        if let ReturnKind::Value(ty) = function.return_kind
            && let Some(ty) = retype.held(
                ty,
                this.function_return(function.id).is_some(),
                this.int64_function_return(function.id).is_some(),
                |n| n.includes(n.components.returns.get(&function.id)),
            )
        {
            function.return_kind = ReturnKind::Value(ty);
        } else if let ReturnKind::Value(ty) = function.return_kind
            && let Some(ty) = retype.container(ty, containers.returns.contains(&function.id))
        {
            function.return_kind = ReturnKind::Value(ty);
        }
        for field in function.object_fields.iter_mut().flatten() {
            if let Some(ty) = retype.held(
                field.ty,
                this.field(field.identity).is_some(),
                this.int64_field(field.identity).is_some(),
                |n| n.includes(n.components.fields.get(&field.identity)),
            ) {
                field.ty = ty;
            } else if let Some(ty) =
                retype.container(field.ty, containers.fields.contains(&field.identity))
            {
                field.ty = ty;
            }
        }
        retype.block(&mut function.body);
    }
    for field in &mut program.fields {
        if let Some(ty) = retype.held(
            field.ty,
            this.field(field.identity).is_some(),
            this.int64_field(field.identity).is_some(),
            |n| n.includes(n.components.fields.get(&field.identity)),
        ) {
            field.ty = ty;
        } else if let Some(ty) =
            retype.container(field.ty, containers.fields.contains(&field.identity))
        {
            field.ty = ty;
        }
    }
    for field in program.objects.shapes.values_mut().flatten() {
        if let ReadyField::ConstructedValue { identity, ty, .. } = field {
            if let Some(held) = retype.held(
                *ty,
                this.field(*identity).is_some(),
                this.int64_field(*identity).is_some(),
                |n| n.includes(n.components.fields.get(identity)),
            ) {
                *ty = held;
            } else if let Some(retyped) =
                retype.container(*ty, containers.fields.contains(identity))
            {
                *ty = retyped;
            }
        }
    }
    for declaration in &mut program.modules {
        retype.binding(&mut declaration.binding);
    }
    visit_mut::program(&mut retype, &mut program);
    program
}
