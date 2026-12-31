//! A fresh record holds the initialized scalar static slots. Its allocation
//! identifies the evaluation, even when there are no static slots.
//! Escaping evaluations keep this same reference on every constructed instance.
use super::{HashMap, HashSet, ReferenceId, Scoping, Visit, name, walk};
use crate::check::class_evaluations;
use crate::check::{Primitive, common_primitive_kinds, static_field_declarations};
use crate::edit_set::EditSet;
use crate::lexical_identity::{LexicalDeclaration, outside_local, resolved_read, resolved_symbol};
use crate::mutable_cell::{self, SLOT};
use crate::rewrite_preconditions::Receiver;
use crate::statement_order::{Position, StatementOrder, execution_scope, iteration_declaration};
use oxc_ast::ast::*;
use oxc_span::{GetSpan, Span};

mod static_methods;

/// Stem passed to `SpelledNames::fresh_prefix` for per-evaluation environment and wrapper fields.
pub(crate) const LOCAL_CLASS_EVALUATION_FIELD_STEM: &str = "__tu_evaluation";

/// The emitted record initializer is an actual source occurrence, recorded
/// by the shared text writer rather than recovered from a generated spelling.
pub struct LocalEnvironments {
    pub source: String,
    pub instance_environment_spans: Vec<(u32, u32)>,
    /// Where each object literal that stands for a constructed instance without members starts.
    pub empty_instance_literals: Vec<u32>,
}

pub fn local_environments(source: &str) -> Option<LocalEnvironments> {
    crate::shared_parse::with(source, |syntax| {
        let syntax = syntax?;
        let scoping = syntax.scoping()?;
        let mut uses = StaticUses {
            scoping,
            bindings: HashMap::new(),
            headers: HashSet::new(),
            iterations: HashMap::new(),
            snapshots: HashMap::new(),
            accesses: HashMap::new(),
            fields: HashMap::new(),
            returns: HashMap::new(),
            declarations: Vec::new(),
            order: StatementOrder::default(),
            ordinary: false,
            candidate_bindings: false,
            identity: String::new(),
        };
        uses.visit_program(&syntax.program);
        if uses.declarations.is_empty() {
            return None;
        }
        // The complete occurrence census is needed only by a local class
        // whose surrounding bindings could actually be captured.
        let scopes: HashSet<_> = uses
            .declarations
            .iter()
            .filter_map(|entry| entry.id.symbol_id.get())
            .map(|symbol| execution_scope(scoping, scoping.symbol_scope_id(symbol)))
            .collect();
        let candidates: HashSet<_> = uses
            .bindings
            .keys()
            .chain(uses.iterations.keys())
            .chain(uses.snapshots.keys())
            .copied()
            .filter(|symbol| {
                scopes.contains(&execution_scope(scoping, scoping.symbol_scope_id(*symbol)))
            })
            .chain(
                uses.declarations
                    .iter()
                    .filter_map(|entry| entry.id.symbol_id.get())
                    .filter(|symbol| {
                        let references = scoping.get_resolved_reference_ids(*symbol);
                        references.iter().any(|reference| {
                            !uses.fields.contains_key(reference)
                                && !uses.returns.contains_key(reference)
                        }) && !references
                            .iter()
                            .any(|reference| uses.returns.contains_key(reference))
                    }),
            )
            .collect();
        if !candidates.is_empty() {
            let mut census = AccessInventory {
                scoping,
                candidates,
                accesses: HashMap::new(),
                shorthand: false,
            };
            census.visit_program(&syntax.program);
            uses.accesses = census.accesses;
        }
        let spans: Vec<_> = uses
            .declarations
            .iter()
            .flat_map(|entry| {
                let named = entry
                    .id
                    .symbol_id
                    .get()
                    .into_iter()
                    .flat_map(|symbol| scoping.get_resolved_reference_ids(symbol))
                    .filter_map(|reference| uses.fields.get(reference).map(|(span, _)| *span));
                let receivers = entry.class.body.body.iter().filter_map(|element| {
                    let ClassElement::PropertyDefinition(field) = element else {
                        return None;
                    };
                    let access = static_access(field)?;
                    matches!(
                        crate::wrappers::typed(&access.object),
                        Expression::ThisExpression(_)
                    )
                    .then_some((access.property.span.start, access.property.span.end))
                });
                named.chain(receivers)
            })
            .collect();
        let mut resolved = HashMap::new();
        if !spans.is_empty() {
            let declarations = static_field_declarations(source, &spans);
            for (span, declaration) in spans.into_iter().zip(declarations) {
                if let Some(field) = declaration {
                    resolved.insert(span, field);
                }
            }
        }
        let methods =
            static_methods::Proofs::of(source, &syntax.program, &uses.declarations, scoping);
        let mut plans = Vec::new();
        let mut types = Vec::new();
        uses.identity = crate::spelled_names::SpelledNames::of(&syntax.program)
            .fresh_prefix(LOCAL_CLASS_EVALUATION_FIELD_STEM);
        for &entry in &uses.declarations {
            if let Some(mut plan) = environment(source, entry, scoping, &uses, &resolved, &methods)
            {
                let start = types.len();
                types.append(&mut plan.types);
                plans.push((entry.class.span, plan, start..types.len()));
            }
        }
        if plans.is_empty() {
            return None;
        }
        let kinds = common_primitive_kinds(source, &types);
        let key = &uses.identity;
        let mut edits = EditSet::new();
        let mut changed = false;
        let mut shared_cells = std::collections::BTreeSet::new();
        let mut generated_environments = HashMap::new();
        let mut empty_instances = HashSet::new();
        for (span, plan, slots) in plans {
            if let Some(kinds) = kinds[slots].iter().copied().collect::<Option<Vec<_>>>() {
                let Environment {
                    text,
                    staging,
                    instances,
                    layout,
                    cells,
                    local_instance_record,
                    wrapped_static_instance,
                    ..
                } = plan;
                let range = span.start as usize..span.end as usize;
                if let Some(record) = local_instance_record {
                    generated_environments.insert(range.clone(), record);
                }
                if !staging.1.is_empty() {
                    edits.insert(staging.0 as usize, staging.1);
                }
                edits.replace(range, text);
                let cell_kinds: Vec<_> = cells.iter().map(|(_, kind)| *kind).collect();
                for (cell, kind) in cells {
                    shared_cells.insert(kind);
                    cell.emit(&mut edits, key, kind);
                }
                if let Some(instances) = instances {
                    if wrapped_static_instance {
                        let members = layout.wrapper_members();
                        instances.emit_wrapped_with_layout(&mut edits, key, &members);
                    } else {
                        let name = layout.emit(
                            &mut edits,
                            key,
                            span.start,
                            &kinds,
                            &cell_kinds,
                            syntax.program.body.first()?.span().start,
                        );
                        empty_instances.extend(instances.emit(&mut edits, key, name.as_deref()));
                    }
                }
                changed = true;
            }
        }
        if !changed {
            return None;
        }
        for kind in shared_cells {
            edits.insert(
                syntax.program.body.first()?.span().start as usize,
                cell_declaration(key, kind),
            );
        }
        // Overlapping environments (a class inside another initializer)
        // need separate evaluation plans. Leave them to the existing refusal.
        let mut instance_environment_spans = Vec::new();
        let mut empty_instance_literals = Vec::new();
        let source = edits
            .apply_recording(source, |original, emitted| {
                if let Some(record) = generated_environments.get(original) {
                    instance_environment_spans.push((
                        (emitted.start + record.start) as u32,
                        (emitted.start + record.end) as u32,
                    ));
                }
                if empty_instances.contains(original) {
                    empty_instance_literals
                        .push((emitted.start + class_evaluations::EMPTY_INSTANCE_LITERAL) as u32);
                }
            })
            .ok()?;
        Some(LocalEnvironments {
            source,
            instance_environment_spans,
            empty_instance_literals,
        })
    })
}

#[derive(Clone, Copy)]
struct LocalBinding {
    position: Option<Position>,
    cell_at: Option<u32>,
}

#[derive(Clone, Copy)]
struct Access {
    span: Span,
    read: bool,
    write: bool,
    shorthand: bool,
}

impl Access {
    fn replacement(self, source: &str, value: String) -> String {
        if self.shorthand {
            format!("{}: {value}", self.span.source_text(source))
        } else {
            value
        }
    }
}

#[derive(Clone, Copy)]
struct LocalClass<'a> {
    class: &'a Class<'a>,
    id: &'a BindingIdentifier<'a>,
    position: Position,
    statement_start: u32,
    may_return: bool,
}

struct StaticUses<'a, 's> {
    scoping: &'s Scoping,
    bindings: HashMap<super::SymbolId, LocalBinding>,
    headers: HashSet<super::SymbolId>,
    iterations: HashMap<super::SymbolId, Span>,
    snapshots: HashMap<super::SymbolId, super::SymbolId>,
    accesses: HashMap<ReferenceId, Access>,
    returns: HashMap<ReferenceId, Position>,
    fields: HashMap<ReferenceId, ((u32, u32), Option<Position>)>,
    order: StatementOrder,
    ordinary: bool,
    candidate_bindings: bool,
    identity: String,
    declarations: Vec<LocalClass<'a>>,
}

impl<'a> Visit<'a> for StaticUses<'a, '_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        // A generator binding is only a candidate here; the checked method
        // capture proof requires an actual closed generator activation.
        let outer = self.ordinary;
        let outer_bindings = self.candidate_bindings;
        self.ordinary = !function.generator && !function.r#async;
        self.candidate_bindings = !function.r#async;
        if self.candidate_bindings
            && let Some(scope) = function.scope_id.get()
        {
            let entry = function
                .body
                .as_ref()
                .and_then(|body| body.statements.first())
                .map(|statement| statement.span().start);
            for parameter in &function.params.items {
                if let Some(binding) =
                    LexicalDeclaration::of_parameter_binding(parameter, scope, self.scoping)
                {
                    self.bindings.insert(
                        binding.symbol,
                        LocalBinding {
                            position: None,
                            cell_at: self
                                .scoping
                                .symbol_is_mutated(binding.symbol)
                                .then_some(entry)
                                .flatten(),
                        },
                    );
                }
            }
        }
        walk::walk_function(self, function, flags);
        self.ordinary = outer;
        self.candidate_bindings = outer_bindings;
    }

    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        let outer = self.ordinary;
        let outer_bindings = self.candidate_bindings;
        self.ordinary = !arrow.r#async;
        self.candidate_bindings = self.ordinary;
        walk::walk_arrow_function_expression(self, arrow);
        self.ordinary = outer;
        self.candidate_bindings = outer_bindings;
    }

    fn visit_for_statement(&mut self, statement: &ForStatement<'a>) {
        if self.candidate_bindings
            && let Some(ForStatementInit::VariableDeclaration(init)) = &statement.init
            && init.kind == VariableDeclarationKind::Let
        {
            self.variables(init, None);
        }
        walk::walk_for_statement(self, statement);
    }
    fn visit_statement(&mut self, statement: &Statement<'a>) {
        if let Statement::ForOfStatement(each) = statement
            && !each.r#await
            && let Some((body, binding)) = iteration_declaration(statement, self.scoping)
            && self
                .scoping
                .symbol_flags(binding.symbol)
                .is_const_variable()
            && !self.scoping.symbol_is_mutated(binding.symbol)
        {
            self.iterations.insert(binding.symbol, body.span());
        }
        walk::walk_statement(self, statement);
    }
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        self.record_snapshots(declaration);
        walk::walk_variable_declaration(self, declaration);
    }
    fn visit_function_body(&mut self, body: &FunctionBody<'a>) {
        self.statement_list(&body.statements, self.ordinary);
    }

    fn visit_block_statement(&mut self, block: &BlockStatement<'a>) {
        // An ordinary enclosing list already supplies a position for uses in
        // its descendants. Only lists with a nominated local declaration need
        // their own positions; no per-statement allocation for unrelated blocks.
        if block
            .body
            .iter()
            .any(|statement| local_class(self.alloc(statement)).is_some())
        {
            self.statement_list(&block.body, false);
        } else {
            walk::walk_block_statement(self, block);
        }
    }

    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        if let Some(Expression::Identifier(id)) = &statement.argument
            && let Some(reference) = id.reference_id.get()
            && let Some(position) = self.order.current()
        {
            self.returns.insert(reference, position);
        }
        walk::walk_return_statement(self, statement);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if let Some(id) = name(&member.object)
            && let Some(reference) = id.reference_id.get()
        {
            let span = member.property.span;
            self.fields
                .insert(reference, ((span.start, span.end), self.order.current()));
        }
        walk::walk_static_member_expression(self, member);
    }
}

impl<'a> StaticUses<'a, '_> {
    /// The actual lexical body entry has initialized this iteration binding.
    /// A nested independent execution is not part of the same evaluation.
    fn iteration_at(&self, symbol: super::SymbolId, entry: LocalClass<'_>) -> bool {
        let Some(class) = entry.id.symbol_id.get() else {
            return false;
        };
        self.iterations
            .get(&symbol)
            .is_some_and(|body| body.contains_inclusive(entry.class.span))
            && execution_scope(self.scoping, self.scoping.symbol_scope_id(symbol))
                == execution_scope(self.scoping, self.scoping.symbol_scope_id(class))
    }

    /// The actual read binding of a parenthesized identifier, with its unique
    /// checked lexical declaration.
    fn read_symbol(&self, mut expression: &Expression<'_>) -> Option<super::SymbolId> {
        while let Expression::ParenthesizedExpression(inner) = expression {
            expression = &inner.expression;
        }
        let Expression::Identifier(id) = expression else {
            return None;
        };
        let reference = id.reference_id.get()?;
        let scope = self.scoping.get_reference(reference).scope_id();
        resolved_read(id, reference, scope, self.scoping).map(|declaration| declaration.symbol)
    }

    /// An initialized immutable local can snapshot a copied activation value
    /// only when its sole initializer reads that activation's iteration binding
    /// directly or through another such local in the same execution.
    fn record_snapshots(&mut self, decl: &VariableDeclaration<'_>) {
        if decl.kind != VariableDeclarationKind::Const {
            return;
        }
        for item in &decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &item.id else {
                continue;
            };
            let Some(symbol) = id.symbol_id.get() else {
                continue;
            };
            let scope = self.scoping.symbol_scope_id(symbol);
            if LexicalDeclaration::of_const(item, decl.kind, scope, self.scoping).is_none() {
                continue;
            }
            let Some(initializer) = &item.init else {
                continue;
            };
            let Some(source) = self.read_symbol(initializer) else {
                continue;
            };
            let root = self
                .snapshots
                .get(&source)
                .copied()
                .or_else(|| self.iterations.contains_key(&source).then_some(source));
            let Some(root) = root else {
                continue;
            };
            let Some(body) = self.iterations.get(&root) else {
                continue;
            };
            let span = self.scoping.symbol_span(symbol);
            if body.contains_inclusive(span)
                && execution_scope(self.scoping, self.scoping.symbol_scope_id(root))
                    == execution_scope(self.scoping, self.scoping.symbol_scope_id(symbol))
            {
                self.snapshots.insert(symbol, root);
            }
        }
    }

    /// The actual iteration header or initialized immutable local receipt in
    /// the selected copied activation. A local alias is never an iteration header.
    fn activation_snapshot_at(&self, symbol: super::SymbolId, entry: LocalClass<'_>) -> bool {
        if let Some(&root) = self.snapshots.get(&symbol) {
            return self.iteration_at(root, entry);
        }
        self.iteration_at(symbol, entry)
    }

    // A loop header has no following statement at which to place a cell.
    // Only the shared update-only write proof can make its value available.
    fn variables(&mut self, decl: &VariableDeclaration<'_>, end: Option<u32>) {
        for item in &decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &item.id else {
                continue;
            };
            let Some(symbol) = id.symbol_id.get() else {
                continue;
            };
            let scope = self.scoping.symbol_scope_id(symbol);
            let cell_at = if LexicalDeclaration::of_const(item, decl.kind, scope, self.scoping)
                .is_some()
            {
                None
            } else if decl.kind == VariableDeclarationKind::Let
                && decl.declarations.len() == 1
                && item.init.is_some()
                && LexicalDeclaration::of_variable(item, decl.kind, scope, self.scoping).is_some()
            {
                if end.is_none() {
                    self.headers.insert(symbol);
                }
                end
            } else {
                continue;
            };
            self.bindings.insert(
                symbol,
                LocalBinding {
                    position: end.and(self.order.current()),
                    cell_at,
                },
            );
        }
    }

    /// Every lexical statement list is evaluated in its actual surrounding
    /// execution. Only the existing ordinary direct function-body proof can
    /// return an environment; a local nonescaping record needs no copied or
    /// suspended capture transport.
    fn statement_list(&mut self, statements: &[Statement<'a>], may_return: bool) {
        let list = self.order.enter_list();
        for (ordinal, statement) in statements.iter().enumerate() {
            self.order
                .enter_statement(list, ordinal, statement.span().start);
            if let Some((class, id)) = local_class(self.alloc(statement))
                && let Some(position) = self.order.current()
            {
                self.declarations.push(LocalClass {
                    class,
                    id,
                    position,
                    statement_start: statement.span().start,
                    may_return,
                });
            }
            if self.candidate_bindings
                && let Statement::VariableDeclaration(decl) = statement
            {
                self.variables(decl, Some(statement.span().end));
            }
            self.visit_statement(statement);
        }
        self.order.exit_list(list);
    }
}

struct AccessInventory<'s> {
    scoping: &'s Scoping,
    candidates: HashSet<super::SymbolId>,
    accesses: HashMap<ReferenceId, Access>,
    shorthand: bool,
}

impl<'a> Visit<'a> for AccessInventory<'_> {
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        let outer = self.shorthand;
        self.shorthand = property.shorthand;
        walk::walk_object_property(self, property);
        self.shorthand = outer;
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if let Some(reference) = id.reference_id.get() {
            let site = self.scoping.get_reference(reference);
            if resolved_symbol(id, reference, site.scope_id(), self.scoping)
                .flatten()
                .is_some_and(|symbol| self.candidates.contains(&symbol))
                && (site.is_read() || site.is_write() || site.flags().is_type())
            {
                self.accesses.insert(
                    reference,
                    Access {
                        span: id.span,
                        read: site.is_read(),
                        write: site.is_write(),
                        shorthand: self.shorthand,
                    },
                );
            }
        }
    }
}

fn local_class<'a>(
    statement: &'a Statement<'a>,
) -> Option<(&'a Class<'a>, &'a BindingIdentifier<'a>)> {
    match statement {
        Statement::ClassDeclaration(class) => Some((class, class.id.as_ref()?)),
        Statement::VariableDeclaration(decl) if decl.kind == VariableDeclarationKind::Const => {
            let [binding] = decl.declarations.as_slice() else {
                return None;
            };
            let (BindingPattern::BindingIdentifier(id), Some(Expression::ClassExpression(class))) =
                (&binding.id, &binding.init)
            else {
                return None;
            };
            // A named expression introduces a second binding. An annotation
            // may expose a different interface from the class's own fields.
            (class.id.is_none() && binding.type_annotation.is_none()).then_some((class, id))
        }
        _ => None,
    }
}

/// A named ordinary method has no installation effect. Both selected
/// instance and static environments retain this same authored signature.
fn ordinary_method<'a, 'b>(method: &'b MethodDefinition<'a>) -> Option<&'b IdentifierName<'a>> {
    let PropertyKey::StaticIdentifier(key) = &method.key else {
        return None;
    };
    (method.kind == MethodDefinitionKind::Method
        && !method.computed
        && method.decorators.is_empty()
        && !method.value.generator
        && !method.value.r#async
        && method.value.body.is_some()
        && method
            .accessibility
            .is_none_or(|a| a == TSAccessibility::Public))
    .then_some(key)
}

#[derive(Default)]
struct Layout {
    statics: Vec<(String, SlotKind)>,
    fields: Vec<(String, usize, Option<String>)>,
    constructor: Option<(String, String)>,
    methods: Vec<String>,
    selected_environment_type: Option<String>,
}

enum SlotKind {
    Primitive(usize),
    Cell(usize),
}

impl Layout {
    fn needed(&self) -> bool {
        self.constructor.is_some() || !self.fields.is_empty() || !self.methods.is_empty()
    }

    fn ensure_evaluation_allocation(
        &self,
        entries: &mut Vec<String>,
        instances: Option<&class_evaluations::Instances>,
        identity: &str,
    ) {
        // Empty records have no VM storage. A fresh field gives this
        // evaluation an allocation even when the class has no static state.
        if (self.needed() || instances.is_some()) && entries.is_empty()
            || self.statics.is_empty()
                && instances.is_some_and(class_evaluations::Instances::has_constructions)
        {
            entries.push(format!("{identity}: true"));
        }
    }

    fn wrapper_members(&self) -> String {
        let mut parts = Vec::new();
        for (field, _, initializer) in &self.fields {
            if let Some(initializer) = initializer {
                parts.push(format!("{field}: ({initializer})"));
            }
        }
        parts.extend(self.methods.iter().cloned());
        parts.join(", ")
    }

    fn emit(
        &self,
        edits: &mut EditSet<'_>,
        key: &str,
        start: u32,
        kinds: &[Primitive],
        cell_kinds: &[Primitive],
        at: u32,
    ) -> Option<String> {
        if !self.needed() {
            return None;
        }
        // The shared declaration supplies only the instance layout. Its
        // constructor receives the exact environment chosen by the caller.
        let name = format!("{key}Instance{start}");
        let mut record = String::new();
        if self.statics.is_empty() {
            record.push_str(&format!("{key}: boolean; "));
        }
        let mut members = String::new();
        let mut initialize = String::new();
        for (field, kind) in &self.statics {
            let ty = match kind {
                SlotKind::Primitive(index) => kinds[*index].keyword().to_string(),
                SlotKind::Cell(index) => cell_type_name(key, cell_kinds[*index]),
            };
            record.push_str(&format!("{field}: {ty}; "));
        }
        for (field, index, value) in &self.fields {
            members.push_str(&format!("{field}: {}; ", kinds[*index].keyword()));
            if let Some(value) = value {
                initialize.push_str(&format!("this.{field} = ({value}); "));
            }
        }
        let mut parameters = String::new();
        if let Some((formals, body)) = &self.constructor {
            parameters = format!(", {formals}");
            initialize.push_str(body);
        }
        let methods = self.methods.join("\n");
        let environment_type = self
            .selected_environment_type
            .clone()
            .unwrap_or_else(|| format!("{{ {record} }}"));
        edits.insert(at as usize, format!(
            "class {name} {{ {members} constructor(readonly {key}: {environment_type}{parameters}) {{ {initialize} }} {methods} }}\n"
        ));
        Some(name)
    }
}

// The factory's immutable scalars travel with the selected evaluation;
// mutable bindings travel by the same selected ordinary cell location.
struct Relocation<'s> {
    scoping: &'s Scoping,
    accesses: &'s HashMap<ReferenceId, Access>,
    source: &'s str,
    class: super::SymbolId,
    within: Span,
    key: &'s str,
    static_side: bool,
    preserve_class_binding: bool,
    headers: &'s HashSet<super::SymbolId>,
    method_captures: class_evaluations::MethodCaptures,
    instance_captures: std::collections::HashMap<u32, (u32, u32)>,
    edits: EditSet<'static>,
    invalid: bool,
    relocated: HashSet<ReferenceId>,
    captures: Vec<super::SymbolId>,
    capture_reads: HashSet<u32>,
}

impl Relocation<'_> {
    fn receiver(&self) -> String {
        if self.static_side {
            "this".to_owned()
        } else {
            format!("this.{}", self.key)
        }
    }

    fn constructor(&mut self, method: &MethodDefinition<'_>) -> Option<(String, String)> {
        if method
            .accessibility
            .is_some_and(|a| a != TSAccessibility::Public)
            || !method.decorators.is_empty()
            || method.value.params.rest.is_some()
            || method.value.params.items.is_empty()
        {
            return None;
        }
        let mut formals = Vec::new();
        for parameter in &method.value.params.items {
            LexicalDeclaration::of_parameter_binding(
                parameter,
                method.value.scope_id.get()?,
                self.scoping,
            )?;
            if parameter.optional
                || parameter.initializer.is_some()
                || parameter.accessibility.is_some()
                || parameter.readonly
                || !matches!(
                    parameter.type_annotation.as_ref()?.type_annotation,
                    TSType::TSNumberKeyword(_)
                        | TSType::TSBooleanKeyword(_)
                        | TSType::TSStringKeyword(_)
                )
            {
                return None;
            }
            formals.push(parameter.span.source_text(self.source));
        }
        let body = method.value.body.as_ref()?;
        self.visit_function_body(body);
        let statements = self
            .edits
            .apply_within(
                self.source,
                body.span.start as usize + 1..body.span.end as usize - 1,
            )
            .ok()?;
        Some((formals.join(", "), statements))
    }

    fn method(&mut self, method: &MethodDefinition<'_>) -> Option<String> {
        let key = ordinary_method(method)?;
        self.static_side = method.r#static;
        walk::walk_function(self, &method.value, oxc_semantic::ScopeFlags::Function);
        self.static_side = false;
        self.edits
            .apply_within(
                self.source,
                key.span.start as usize..method.span.end as usize,
            )
            .ok()
    }
}

impl<'a> Visit<'a> for Relocation<'_> {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        let Some(reference) = id.reference_id.get() else {
            self.invalid = true;
            return;
        };
        let Some(symbol) = self.scoping.get_reference(reference).symbol_id() else {
            return;
        };
        if symbol == self.class {
            self.relocated.insert(reference);
            // A returned class static method's lexical class binding selects
            // the evaluation record itself. Keep it as an ordinary late
            // binding so the shared callable closure conversion carries that
            // record even when the method is read as a detached function value.
            if !self.static_side || !self.preserve_class_binding {
                self.edits.replace(
                    id.span.start as usize..id.span.end as usize,
                    self.receiver(),
                );
            }
        } else if outside_local(self.scoping, symbol, self.within) {
            let scope = self.scoping.get_reference(reference).scope_id();
            let Some(access) = self.accesses.get(&reference).copied() else {
                self.invalid = true;
                return;
            };
            let mut shared = self.scoping.symbol_is_mutated(symbol);
            if self.static_side {
                let binding = self.scoping.symbol_span(symbol);
                self.method_captures
                    .reads
                    .insert(id.span.start, (binding.start, binding.end));
                if self.headers.contains(&symbol) {
                    shared = false;
                    self.method_captures.headers.insert(binding.start);
                }
            } else if !shared {
                let binding = self.scoping.symbol_span(symbol);
                self.instance_captures
                    .insert(id.span.start, (binding.start, binding.end));
            }
            if !shared && resolved_read(id, reference, scope, self.scoping).is_none() {
                self.invalid = true;
                return;
            }
            self.capture_reads.insert(id.span.start);
            let index = self
                .captures
                .iter()
                .position(|&s| s == symbol)
                .unwrap_or_else(|| {
                    self.captures.push(symbol);
                    self.captures.len() - 1
                });
            let key = self.key;
            let receiver = self.receiver();
            let mut value = format!("{receiver}.{key}capture{index}");
            if shared {
                value.push('.');
                value.push_str(SLOT);
            }
            self.edits.replace(
                id.span.start as usize..id.span.end as usize,
                access.replacement(self.source, value),
            );
        }
    }

    fn visit_class(&mut self, _: &Class<'a>) {
        self.invalid = true;
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {
        self.invalid = true;
    }
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {
        self.invalid = true;
    }
}

struct CellPlan {
    name: String,
    initial: String,
    at: u32,
    outside: Vec<(Span, String)>,
}

struct CapturedCell {
    plan: CellPlan,
    class_uses: Vec<(Span, String)>,
    demand: class_evaluations::MutableCapture,
}

impl CellPlan {
    fn of(
        source: &str,
        symbol: super::SymbolId,
        at: u32,
        class: Span,
        uses: &StaticUses<'_, '_>,
    ) -> Option<CapturedCell> {
        let binding = uses.scoping.symbol_span(symbol);
        let name = format!("{}Binding{}", uses.identity, binding.start);
        let mut outside = Vec::new();
        let mut class_uses = Vec::new();
        let mut demand = class_evaluations::MutableCapture {
            binding: (binding.start, binding.end),
            uses: Default::default(),
            entry_reads: Default::default(),
        };
        for reference in uses.scoping.get_resolved_reference_ids(symbol) {
            let access = *uses.accesses.get(reference)?;
            if demand
                .uses
                .insert(
                    (access.span.start, access.span.end),
                    (access.read, access.write),
                )
                .is_some()
            {
                return None;
            }
            if access.span.start < at {
                // This is only a candidate earlier read. The checked placement
                // receipt must authenticate the exact occurrence set before
                // any class/cell source edit is published.
                if !access.read || access.write {
                    return None;
                }
                demand
                    .entry_reads
                    .insert((access.span.start, access.span.end));
                continue;
            }
            let value = access.replacement(source, format!("{name}.{SLOT}"));
            if class.contains_inclusive(access.span) {
                class_uses.push((access.span, value));
            } else {
                outside.push((access.span, value));
            }
        }
        Some(CapturedCell {
            plan: Self {
                name,
                initial: binding.source_text(source).to_string(),
                at,
                outside,
            },
            class_uses,
            demand,
        })
    }

    fn emit(self, edits: &mut EditSet<'_>, key: &str, kind: Primitive) {
        let class = cell_type_name(key, kind);
        edits.insert(
            self.at as usize,
            format!("\nconst {} = new {class}({});\n", self.name, self.initial),
        );
        for (span, text) in self.outside {
            edits.replace(span.start as usize..span.end as usize, text);
        }
    }
}

/// The early source phase renders the same storage class as closure cells.
/// It is rechecked as ordinary source, so no synthetic semantic IDs survive.
fn cell_type_name(key: &str, kind: Primitive) -> String {
    format!("{key}Cell_{}", kind.keyword())
}

fn cell_declaration(key: &str, kind: Primitive) -> String {
    use oxc_ast::builder::AstBuilder;
    use oxc_codegen::{Codegen, Context, Gen};
    let allocator = oxc_allocator::Allocator::default();
    let builder = AstBuilder::new(&allocator);
    let span = Span::new(0, 0);
    let annotation = || {
        let ty = match kind {
            Primitive::Number => TSType::new_ts_number_keyword(span, &builder),
            Primitive::String => TSType::new_ts_string_keyword(span, &builder),
            Primitive::Boolean => TSType::new_ts_boolean_keyword(span, &builder),
        };
        Some(TSTypeAnnotation::boxed(span, ty, &builder))
    };
    let statement = mutable_cell::declaration(
        &builder,
        allocator.alloc_str(&cell_type_name(key, kind)),
        mutable_cell::CellSites {
            class: span,
            field: span,
            constructor: span,
            argument: span,
            write: span,
            value: span,
        },
        annotation(),
        annotation(),
    );
    let mut codegen = Codegen::new();
    statement.print(&mut codegen, Context::default());
    format!("{}\n", codegen.into_source_text())
}

struct Environment {
    layout: Layout,
    text: String,
    staging: (u32, String),
    instances: Option<class_evaluations::Instances>,
    cells: Vec<(CellPlan, Primitive)>,
    types: Vec<Vec<(u32, u32)>>,
    local_instance_record: Option<std::ops::Range<usize>>,
    wrapped_static_instance: bool,
}

struct CaptureSlots {
    captures: Vec<String>,
    cells: Vec<CellPlan>,
    mutable: Vec<class_evaluations::MutableCapture>,
    static_edits: EditSet<'static>,
}

#[derive(Clone, Copy)]
enum CaptureHome {
    Ordinary,
    DirectStatic,
    InstanceSnapshot,
}

fn capture_slots(
    source: &str,
    entry: LocalClass<'_>,
    uses: &StaticUses<'_, '_>,
    symbols: &[super::SymbolId],
    home: CaptureHome,
    layout: &mut Layout,
    types: &mut Vec<Vec<(u32, u32)>>,
) -> Option<CaptureSlots> {
    let scoping = uses.scoping;
    let mut captures = Vec::new();
    let mut cells = Vec::new();
    let mut static_edits = EditSet::new();
    let mut mutable = Vec::new();
    for (index, capture) in symbols.iter().copied().enumerate() {
        let binding = if matches!(home, CaptureHome::InstanceSnapshot) {
            // The local instance receipt has already authenticated every
            // immutable activation snapshot at its declaration and initialization.
            None
        } else {
            let binding = uses.bindings.get(&capture)?;
            if (!matches!(home, CaptureHome::DirectStatic)
                && scoping.symbol_scope_id(capture)
                    != scoping.symbol_scope_id(entry.id.symbol_id.get()?))
                || binding
                    .position
                    .is_some_and(|at| !uses.order.precedes(at, Some(entry.position)))
            {
                return None;
            }
            Some(binding)
        };
        let span = scoping.symbol_span(capture);
        let slot = format!("{}capture{index}", uses.identity);
        let iteration =
            matches!(home, CaptureHome::DirectStatic) && uses.headers.contains(&capture);
        // A callback created in the update can run later, during the body.
        if iteration
            && scoping.get_resolved_references(capture).any(|reference| {
                reference.is_write()
                    && execution_scope(scoping, reference.scope_id())
                        != execution_scope(scoping, scoping.symbol_scope_id(capture))
            })
        {
            return None;
        }
        if scoping.symbol_is_mutated(capture) && !iteration {
            let cell = CellPlan::of(source, capture, binding?.cell_at?, entry.class.span, uses)?;
            for (at, text) in &cell.class_uses {
                static_edits.replace(at.start as usize..at.end as usize, text.clone());
            }
            captures.push(format!("{slot}: {}", cell.plan.name));
            layout.statics.push((slot, SlotKind::Cell(cells.len())));
            mutable.push(cell.demand);
            cells.push(cell.plan);
        } else {
            captures.push(format!("{slot}: {}", span.source_text(source)));
            layout
                .statics
                .push((slot, SlotKind::Primitive(types.len())));
            types.push(vec![(span.start, span.end)]);
        }
    }
    Some(CaptureSlots {
        captures,
        cells,
        mutable,
        static_edits,
    })
}

// Only direct reads in the initializer itself can bypass publication. A
// helper using the outer binding still needs the ordinary statement order proof.
fn static_access<'a, 'b>(
    field: &'b PropertyDefinition<'a>,
) -> Option<&'b StaticMemberExpression<'a>> {
    let Expression::StaticMemberExpression(access) = crate::wrappers::typed(field.value.as_ref()?)
    else {
        return None;
    };
    (field.r#static && !access.optional).then_some(access)
}

#[derive(Default)]
struct StaticSchedule {
    entries: Vec<(String, u32, Span)>,
    slots: HashSet<(u32, u32)>,
    dependencies: HashMap<u32, u32>,
}

impl StaticSchedule {
    fn field(
        &mut self,
        field: &PropertyDefinition<'_>,
        class: &Class<'_>,
        resolved: &HashMap<(u32, u32), (u32, u32)>,
        relocation: &mut Relocation<'_>,
        layout: &mut Layout,
        types: &mut Vec<Vec<(u32, u32)>>,
    ) -> Option<()> {
        let PropertyKey::StaticIdentifier(key) = &field.key else {
            return None;
        };
        // Function properties need their class descriptors. In particular,
        // __proto__ in a record literal would set its prototype.
        if field.declare
            || field
                .accessibility
                .is_some_and(|a| a != TSAccessibility::Public)
            || field.computed
            || !field.decorators.is_empty()
            || (field.r#static && super::FUNCTION_MEMBERS.contains(&key.name.as_str()))
        {
            return None;
        }
        if !field.r#static && field.value.is_none() {
            if field.optional || field.definite || field.type_annotation.is_none() {
                return None;
            }
            types.push(vec![(key.span.start, key.span.end)]);
            layout
                .fields
                .push((key.name.to_string(), types.len() - 1, None));
            return Some(());
        }
        let value = field.value.as_ref()?;
        let span = value.span();
        if let Some(access) = static_access(field)
            && let Some(&installed) =
                resolved.get(&(access.property.span.start, access.property.span.end))
            && self.slots.contains(&installed)
        {
            if !matches!(
                crate::wrappers::typed(&access.object),
                Expression::ThisExpression(_)
            ) {
                let reference = name(&access.object)?.reference_id.get()?;
                // The outer binding of an anonymous class expression is still uninitialized.
                if class.id.is_none()
                    || relocation.scoping.get_reference(reference).symbol_id()
                        != Some(relocation.class)
                {
                    return None;
                }
                relocation.relocated.insert(reference);
            }
            self.dependencies.insert(span.start, installed.0);
        } else {
            let mut home = Receiver::default();
            home.visit_expression(value);
            if home.found {
                return None;
            }
        }
        types.push(vec![(key.span.start, key.span.end), (span.start, span.end)]);
        if !field.r#static {
            relocation.visit_expression(value);

            let initializer = relocation
                .edits
                .apply_within(relocation.source, span.start as usize..span.end as usize)
                .ok()?;
            layout
                .fields
                .push((key.name.to_string(), types.len() - 1, Some(initializer)));
            return Some(());
        }
        layout
            .statics
            .push((key.name.to_string(), SlotKind::Primitive(types.len() - 1)));
        self.slots.insert((key.span.start, key.span.end));
        self.entries
            .push((key.name.to_string(), key.span.start, span));
        Some(())
    }

    fn initialize(
        self,
        source: &str,
        identity: &str,
        static_edits: &EditSet<'_>,
    ) -> Option<(String, Vec<String>)> {
        let Self {
            entries: static_entries,
            dependencies,
            ..
        } = self;
        let mut staging = String::new();
        let mut entries = Vec::new();
        let temporary = |at: u32| format!("{}static{at}", identity);
        for (field, at, span) in static_entries {
            let value = if let Some(&earlier) = dependencies.get(&span.start) {
                temporary(earlier)
            } else {
                static_edits
                    .apply_within(source, span.start as usize..span.end as usize)
                    .ok()?
            };
            if dependencies.is_empty() {
                entries.push(format!("{field}: ({value})"));
            } else {
                // Evaluating a field again could repeat a write or observe later effects.
                let slot = temporary(at);
                staging.push_str(&format!("const {slot} = ({value});\n"));
                entries.push(format!("{field}: {slot}"));
            }
        }
        Some((staging, entries))
    }
}

fn local_instance_proof(
    source: &str,
    entry: LocalClass<'_>,
    uses: &StaticUses<'_, '_>,
    relocation: &Relocation<'_>,
    references: &[ReferenceId],
    static_methods: Option<&std::collections::HashSet<(u32, u32)>>,
) -> (Option<class_evaluations::Local>, bool) {
    // Only a checked, closed local constructor/instance consumer census
    // can extend a nonescaping environment beyond static slot access.
    let snapshot_capture = !relocation.captures.is_empty()
        && relocation.method_captures.reads.is_empty()
        && relocation
            .captures
            .iter()
            .all(|&symbol| uses.activation_snapshot_at(symbol, entry));
    let local = if (relocation.captures.is_empty() || snapshot_capture)
        && !references
            .iter()
            .any(|reference| uses.returns.contains_key(reference))
        && references.iter().any(|reference| {
            !uses.fields.contains_key(reference) && !uses.returns.contains_key(reference)
        }) {
        class_evaluations::local(
            source,
            entry.id.span.start,
            entry.class.span.start,
            class_evaluations::LocalInputs {
                static_methods,
                instance_captures: snapshot_capture.then_some(&relocation.instance_captures),
            },
        )
    } else {
        None
    };
    (local, snapshot_capture)
}

fn environment(
    source: &str,
    entry: LocalClass<'_>,
    scoping: &Scoping,
    uses: &StaticUses<'_, '_>,
    resolved: &HashMap<(u32, u32), (u32, u32)>,
    method_proofs: &static_methods::Proofs,
) -> Option<Environment> {
    let LocalClass {
        class,
        id,
        position,
        statement_start,
        may_return,
    } = entry;
    let symbol = id.symbol_id.get()?;
    let references = scoping.get_resolved_reference_ids(symbol);
    if class.declare
        || class.heritage.is_some()
        || !class.decorators.is_empty()
        || !scoping.symbol_redeclarations(symbol).is_empty()
        || references.is_empty()
    {
        return None;
    }
    let static_methods = method_proofs.plans.get(&symbol);
    let mut schedule = StaticSchedule::default();
    let mut methods = Vec::new();
    let mut types = Vec::new();
    let mut layout = Layout::default();

    let returned_class = references.iter().any(|reference| {
        !uses.fields.contains_key(reference) && uses.returns.contains_key(reference)
    });
    let mut relocation = Relocation {
        scoping,
        accesses: &uses.accesses,
        source,
        class: symbol,
        within: class.span,
        key: &uses.identity,
        static_side: false,
        preserve_class_binding: returned_class,
        headers: &uses.headers,
        method_captures: Default::default(),
        instance_captures: Default::default(),
        edits: EditSet::new(),
        relocated: HashSet::new(),
        captures: Vec::new(),
        capture_reads: HashSet::new(),
        invalid: false,
    };
    for element in &class.body.body {
        if let ClassElement::MethodDefinition(method) = element {
            if method.r#static {
                static_methods?;
            } else {
                let mut home = Receiver {
                    allow_this: true,
                    ..Receiver::default()
                };
                walk::walk_function(&mut home, &method.value, oxc_semantic::ScopeFlags::Function);
                if home.found {
                    return None;
                }
            }
            if method.kind == MethodDefinitionKind::Constructor {
                if layout.constructor.is_some() {
                    return None;
                }
                layout.constructor = Some(relocation.constructor(method)?);
                continue;
            }
            let entries = if method.r#static {
                &mut methods
            } else {
                &mut layout.methods
            };
            entries.push(relocation.method(method)?);
            continue;
        }
        let ClassElement::PropertyDefinition(field) = element else {
            return None;
        };
        schedule.field(
            field,
            class,
            resolved,
            &mut relocation,
            &mut layout,
            &mut types,
        )?;
    }
    if relocation.invalid {
        return None;
    }
    // A hoisted function could run from an initializer, when only some slots
    // exist. Require every use to follow installation in the same execution.
    let scope = execution_scope(scoping, scoping.symbol_scope_id(symbol));
    let (local, snapshot_capture) = local_instance_proof(
        source,
        entry,
        uses,
        &relocation,
        references,
        static_methods.map(|methods| &methods.declarations),
    );
    let mut escapes = false;
    for reference in references {
        let at = if let Some((property, at)) = uses.fields.get(reference) {
            let field = resolved
                .get(property)
                .is_some_and(|declaration| schedule.slots.contains(declaration));
            let called = static_methods.is_some_and(|methods| {
                method_proofs
                    .calls
                    .get(reference)
                    .is_some_and(|declaration| methods.declarations.contains(declaration))
            });
            if !field && !called {
                return None;
            }
            if relocation.relocated.contains(reference) {
                continue;
            }
            *at
        } else if local.as_ref().is_some_and(|local| {
            uses.accesses.get(reference).is_some_and(|access| {
                local
                    .references
                    .contains(&(access.span.start, access.span.end))
            })
        }) {
            continue;
        } else {
            escapes = true;
            Some(*uses.returns.get(reference)?)
        };
        if !uses.order.precedes(position, at)
            || execution_scope(scoping, scoping.get_reference(*reference).scope_id()) != scope
        {
            return None;
        }
    }
    // Initializers moved into a constructor could bind to one of its formals.
    if layout.constructor.is_some() {
        if !escapes || layout.fields.iter().any(|(_, _, value)| value.is_some()) {
            return None;
        }
    } else if layout.fields.iter().any(|(_, _, value)| value.is_none()) {
        return None;
    }
    if (escapes && !may_return)
        || (layout.needed() && !escapes && local.is_none())
        || ((layout.needed() || local.is_some())
            && (class.r#abstract || class.type_parameters.is_some()))
        || static_methods
            .is_some_and(|methods| !methods.proved_this(&schedule.slots, method_proofs))
    {
        return None;
    }
    let capturing = !relocation.method_captures.reads.is_empty();
    if !capturing && static_methods.is_some_and(|methods| !methods.closed) {
        return None;
    }
    let CaptureSlots {
        captures,
        cells,
        mutable,
        static_edits,
    } = capture_slots(
        source,
        entry,
        uses,
        &relocation.captures,
        if capturing && !escapes {
            CaptureHome::DirectStatic
        } else if local.is_some() && snapshot_capture {
            CaptureHome::InstanceSnapshot
        } else {
            CaptureHome::Ordinary
        },
        &mut layout,
        &mut types,
    )?;
    let local_instance = local.is_some();
    let (instances, cells) = if escapes {
        let returned = class_evaluations::returned(
            source,
            id.span.start,
            class.span.start,
            class_evaluations::ReturnedInputs {
                capture_reads: &relocation.capture_reads,
                mutable: &mutable,
                static_methods: static_methods.map(|methods| &methods.declarations),
                detached_static_methods: static_methods.map(|methods| &methods.receiver_free),
                method_bearing_layout: layout.needed() && static_methods.is_some(),
                method_captures: &relocation.method_captures,
            },
        )?;
        layout.selected_environment_type = returned.environment_type;
        if returned.captures.len() != cells.len() {
            return None;
        }
        (
            Some(returned.instances),
            cells.into_iter().zip(returned.captures).collect(),
        )
    } else if capturing {
        let kinds = class_evaluations::method_captures(
            source,
            id.span.start,
            class.span.start,
            &static_methods?.declarations,
            &relocation.method_captures,
            &mutable,
        )?;
        (None, cells.into_iter().zip(kinds).collect())
    } else if mutable.is_empty() {
        (local.map(|local| local.instances), Vec::new())
    } else {
        return None;
    };
    let (staging, mut entries) = schedule.initialize(source, &uses.identity, &static_edits)?;
    entries.extend(captures);
    entries.extend(methods);
    layout.ensure_evaluation_allocation(&mut entries, instances.as_ref(), &uses.identity);
    let record = format!("{{ {} }}", entries.join(", "));
    let prefix = if class.id.is_some() {
        format!("const {} = ", id.name)
    } else {
        String::new()
    };
    let local_instance_record = local_instance.then_some(prefix.len()..prefix.len() + record.len());
    let wrapped_static_instance = local_instance && static_methods.is_some() && layout.needed();
    if instances
        .as_ref()
        .is_some_and(class_evaluations::Instances::needs_layout)
        && (!layout.needed() || wrapped_static_instance)
    {
        return None;
    }
    if wrapped_static_instance
        && layout
            .fields
            .iter()
            .any(|(name, _, _)| super::FUNCTION_MEMBERS.contains(&name.as_str()))
    {
        return None;
    }
    let text = if class.id.is_some() {
        format!("{prefix}{record};")
    } else {
        record
    };
    Some(Environment {
        layout,
        instances,
        cells,
        text,
        staging: (statement_start, staging),
        types,
        local_instance_record,
        wrapped_static_instance,
    })
}
