//! A helper class that holds the behaviour which builds it, erased on the checked AST:
//! `class Listener { constructor(private owner: Game) {} Fire() { this.owner.Ping(); } }` with
//! `new Listener(this)` in `Game` becomes a helper whose constructor and layout have no owner and
//! whose calls and field accesses run on the program itself.
//!
//! Why not leave the owner in the helper: a behaviour is the program, not an object in its heap,
//! and a call through its handle would be an event sent to the running program instead of a call
//! in this one. Why the rewrite is on the checked AST: the original text is what Node runs and
//! what the checker sees, and the erasure is the representation the lowering needs, not a change
//! Node could show.
mod before_events;
mod construction_roots;

use super::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_semantic::ReferenceId;
use oxc_span::GetSpan;
use oxc_syntax::scope::ScopeFlags;
use std::collections::HashMap;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::Site;
use typeudon_frontend_registration::top_level;

pub struct Erased {
    pub scoping: Scoping,
    pub rewritten: bool,
}

/// Whether the source may hold a behaviour in a helper class: a plain class's constructor takes
/// a parameter typed by a behaviour class, or a behaviour class implements an interface or uses
/// its `this` as a value, which a generated view may hold. A sound over-approximation for recording the
/// binding facts `before_events` reads; the checked pass decides the holders.
pub fn may_hold(source: &str) -> bool {
    if !typeudon_frontend_registration::spelled_names::may_spell(source, "UdonBehaviour")
        && !typeudon_frontend_registration::spelled_names::may_spell(source, "TypeUdonBehaviour")
    {
        return false;
    }
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return false;
        };
        let Some(scoping) = syntax.scoping() else {
            return false;
        };
        let program = &syntax.program;
        let mut behaviours: HashSet<SymbolId> = HashSet::default();
        let mut classes: std::vec::Vec<&Class<'_>> = std::vec::Vec::new();
        for statement in &program.body {
            let Some(class) = top_level::declared_class(statement) else {
                continue;
            };
            let Some(id) = class.id.as_ref() else {
                continue;
            };
            // Why any decorator or base: this prefilter runs before the check, which decides
            // whether the class is a behaviour.
            if !class.decorators.is_empty() || class.heritage.is_some() {
                if !class.implements.is_empty()
                    || typeudon_frontend_registration::check::passes_this(class)
                {
                    return true;
                }
                behaviours.insert(id.symbol_id());
            }
            classes.push(class);
        }
        if behaviours.is_empty() {
            return false;
        }
        classes.iter().any(|class| {
            let Some(id) = class.id.as_ref() else {
                return false;
            };
            if behaviours.contains(&id.symbol_id()) {
                return false;
            }
            class.body.body.iter().any(|member| {
                let ClassElement::MethodDefinition(method) = member else {
                    return false;
                };
                if method.kind != MethodDefinitionKind::Constructor {
                    return false;
                }
                method.value.params.items.iter().any(|parameter| {
                    let Some(TSType::TSTypeReference(reference)) = parameter
                        .type_annotation
                        .as_ref()
                        .map(|annotation| &annotation.type_annotation)
                    else {
                        return false;
                    };
                    let TSTypeName::IdentifierReference(name) = &reference.type_name else {
                        return false;
                    };
                    name.reference_id
                        .get()
                        .and_then(|reference| scoping.get_reference(reference).symbol_id())
                        .is_some_and(|symbol| behaviours.contains(&symbol))
                })
            })
        })
    })
}

struct Holder {
    class: SymbolId,
    class_start: u32,
    name: String,
    behaviour: SymbolId,
    position: usize,
    constructor_start: u32,
    parameter_binding: u32,
    declaration: Option<Assigned>,
}

struct Assigned {
    field: Span,
    field_key: u32,
    statement: Span,
    target: Span,
    target_property: u32,
}

fn holder(class: &Class<'_>, behaviours: &HashSet<SymbolId>, scoping: &Scoping) -> Option<Holder> {
    let symbol = class.id.as_ref()?.symbol_id.get()?;
    if behaviours.contains(&symbol) || class.type_parameters.is_some() {
        return None;
    }
    let mut constructors = class.body.body.iter().filter_map(|member| match member {
        ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor =>
        {
            Some(method)
        }
        _ => None,
    });
    let constructor = constructors.next()?;
    if constructors.next().is_some() {
        return None;
    }
    let parameters = &constructor.value.params;
    let mut found = None;
    for (position, parameter) in parameters.items.iter().enumerate() {
        let Some(TSType::TSTypeReference(reference)) = parameter
            .type_annotation
            .as_ref()
            .map(|annotation| &annotation.type_annotation)
        else {
            continue;
        };
        let TSTypeName::IdentifierReference(name) = &reference.type_name else {
            continue;
        };
        let Some(behaviour) = name
            .reference_id
            .get()
            .and_then(|id| scoping.get_reference(id).symbol_id())
        else {
            continue;
        };
        if !behaviours.contains(&behaviour) {
            continue;
        }
        let BindingPattern::BindingIdentifier(binding) = &parameter.pattern else {
            return None;
        };
        if found.is_some()
            || reference.type_arguments.is_some()
            || parameter.optional
            || parameter.initializer.is_some()
            || !parameter.decorators.is_empty()
        {
            return None;
        }
        let property = parameter.has_modifier();
        let declaration = if property {
            if !scoping
                .get_resolved_reference_ids(binding.symbol_id())
                .is_empty()
            {
                return None;
            }
            None
        } else {
            Some(assigned_field(
                class,
                constructor,
                binding,
                behaviour,
                scoping,
            )?)
        };
        let name = match &declaration {
            Some((name, _)) => *name,
            None => binding.name.as_str(),
        };
        found = Some(Holder {
            class: symbol,
            class_start: class
                .id
                .as_ref()
                .map_or(class.span.start, |id| id.span.start),
            name: name.to_owned(),
            behaviour,
            position,
            constructor_start: constructor.span.start,
            parameter_binding: binding.span.start,
            declaration: declaration.map(|(_, assigned)| assigned),
        });
    }
    found
}

fn assigned_field<'s>(
    class: &'s Class<'_>,
    constructor: &MethodDefinition<'s>,
    parameter: &BindingIdentifier<'s>,
    behaviour: SymbolId,
    scoping: &Scoping,
) -> Option<(&'s str, Assigned)> {
    let uses = scoping.get_resolved_reference_ids(parameter.symbol_id());
    let &[only] = &uses else {
        return None;
    };
    let body = constructor.value.body.as_ref()?;
    struct Returns(bool);
    impl<'a> Visit<'a> for Returns {
        fn visit_return_statement(&mut self, _: &ReturnStatement<'a>) {
            self.0 = true;
        }
        fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    }
    let mut returns = Returns(false);
    returns.visit_function_body(body);
    if returns.0 {
        return None;
    }
    let (statement, target) = body.statements.iter().find_map(|statement| {
        let Statement::ExpressionStatement(expression) = statement else {
            return None;
        };
        let Expression::AssignmentExpression(assignment) = &expression.expression else {
            return None;
        };
        let AssignmentTarget::StaticMemberExpression(target) = &assignment.left else {
            return None;
        };
        let Expression::Identifier(value) = &assignment.right else {
            return None;
        };
        (assignment.operator == AssignmentOperator::Assign
            && !target.optional
            && matches!(target.object, Expression::ThisExpression(_))
            && value.reference_id() == *only)
            .then_some((expression.span, target))
    })?;
    let name = target.property.name.as_str();
    let mut fields = class.body.body.iter().filter_map(|member| match member {
        ClassElement::PropertyDefinition(field)
            if matches!(&field.key, PropertyKey::StaticIdentifier(key) if key.name == name)
                && !field.computed =>
        {
            Some(field)
        }
        _ => None,
    });
    let field = fields.next()?;
    if fields.next().is_some()
        || field.r#static
        || field.declare
        || field.optional
        || field.definite
        || field.value.is_some()
        || !field.decorators.is_empty()
    {
        return None;
    }
    let Some(TSType::TSTypeReference(declared)) = field
        .type_annotation
        .as_ref()
        .map(|annotation| &annotation.type_annotation)
    else {
        return None;
    };
    let TSTypeName::IdentifierReference(declared_name) = &declared.type_name else {
        return None;
    };
    let declared_behaviour = declared_name
        .reference_id
        .get()
        .and_then(|id| scoping.get_reference(id).symbol_id())?;
    if declared_behaviour != behaviour || declared.type_arguments.is_some() {
        return None;
    }
    let key = match &field.key {
        PropertyKey::StaticIdentifier(key) => key.span.start,
        _ => field.key.span().start,
    };
    Some((
        name,
        Assigned {
            field: field.span,
            field_key: key,
            statement,
            target: target.span,
            target_property: target.property.span.start,
        },
    ))
}

#[derive(Clone)]
enum ActionKind {
    Call {
        member: Site<typeudon_frontend_registration::site::MemberName>,
        call: Span,
    },
    Field {
        member: Site<typeudon_frontend_registration::site::MemberName>,
    },
}

#[derive(Clone)]
struct Action {
    class: SymbolId,
    owner: Span,
    owner_property: u32,
    kind: ActionKind,
}

#[derive(Clone)]
struct Construction {
    class: SymbolId,
    new: Span,
    position: usize,
}

struct Finder<'s> {
    scoping: &'s Scoping,
    holders: &'s HashMap<SymbolId, Holder>,
    lexical: std::vec::Vec<Option<SymbolId>>,
    frames: std::vec::Vec<Option<SymbolId>>,
    pending: Option<Option<SymbolId>>,
    refused: HashSet<SymbolId>,
    constructions_refs: HashSet<ReferenceId>,
    actions: std::vec::Vec<Action>,
    constructions: std::vec::Vec<Construction>,
}

impl Finder<'_> {
    fn this_class(&self) -> Option<SymbolId> {
        self.frames.last().copied().flatten()
    }

    fn instance_frame(&self, is_static: bool, computed: bool) -> Option<SymbolId> {
        if is_static || computed {
            return None;
        }
        self.lexical.last().copied().flatten()
    }

    fn owner_read(&self, member: &StaticMemberExpression<'_>) -> Option<SymbolId> {
        if member.optional || !matches!(member.object, Expression::ThisExpression(_)) {
            return None;
        }
        let class = self.this_class()?;
        let holder = self.holders.get(&class)?;
        (holder.name.as_str() == member.property.name.as_str()).then_some(class)
    }
}

impl<'a> Visit<'a> for Finder<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        self.lexical
            .push(class.id.as_ref().and_then(|id| id.symbol_id.get()));
        self.frames.push(None);
        walk::walk_class(self, class);
        self.frames.pop();
        self.lexical.pop();
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        self.pending = Some(self.instance_frame(method.r#static, method.computed));
        walk::walk_method_definition(self, method);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        let frame = self.pending.take().flatten();
        self.frames.push(frame);
        walk::walk_function(self, function, flags);
        self.frames.pop();
    }

    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        self.frames
            .push(self.instance_frame(property.r#static, property.computed));
        walk::walk_property_definition(self, property);
        self.frames.pop();
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !call.optional
            && let Expression::StaticMemberExpression(method) = &call.callee
            && !method.optional
            && let Expression::StaticMemberExpression(owner) = &method.object
            && let Some(class) = self.owner_read(owner)
        {
            self.actions.push(Action {
                class,
                owner: owner.span,
                owner_property: owner.property.span.start,
                kind: ActionKind::Call {
                    member: Site::of_oxc(method),
                    call: call.span,
                },
            });
            if let Some(arguments) = &call.type_arguments {
                self.visit_ts_type_parameter_instantiation(arguments);
            }
            self.visit_arguments(&call.arguments);
            return;
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if !member.optional
            && let Expression::StaticMemberExpression(owner) = &member.object
            && let Some(class) = self.owner_read(owner)
        {
            self.actions.push(Action {
                class,
                owner: owner.span,
                owner_property: owner.property.span.start,
                kind: ActionKind::Field {
                    member: Site::of_oxc(member),
                },
            });
            return;
        }
        for class in self.lexical.iter().flatten() {
            if matches!(member.object, Expression::ThisExpression(_))
                && self.holders.get(class).is_some_and(|holder| {
                    holder.name.as_str() == member.property.name.as_str()
                        && holder
                            .declaration
                            .as_ref()
                            .is_none_or(|assigned| assigned.target != member.span)
                })
            {
                self.refused.insert(*class);
            }
        }
        walk::walk_static_member_expression(self, member);
    }

    fn visit_new_expression(&mut self, new: &NewExpression<'a>) {
        if let Expression::Identifier(callee) = &new.callee
            && let Some(class) = self
                .scoping
                .get_reference(callee.reference_id())
                .symbol_id()
            && let Some(holder) = self.holders.get(&class)
        {
            let argument = new.arguments.get(holder.position);
            if new.type_arguments.is_none()
                && self.this_class() == Some(holder.behaviour)
                && matches!(argument, Some(Argument::ThisExpression(_)))
                && !new
                    .arguments
                    .iter()
                    .take(holder.position)
                    .any(|argument| matches!(argument, Argument::SpreadElement(_)))
            {
                self.constructions_refs.insert(callee.reference_id());
                self.constructions.push(Construction {
                    class,
                    new: new.span,
                    position: holder.position,
                });
            } else {
                self.refused.insert(class);
            }
        }
        walk::walk_new_expression(self, new);
    }
}

struct Mutator<'a> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    owners: HashSet<SpanKey>,
    new_arguments: HashMap<SpanKey, usize>,
    error: Option<anyhow::Error>,
}

type SpanKey = (u32, u32);

fn span_key(span: Span) -> SpanKey {
    (span.start, span.end)
}

impl<'a> VisitMut<'a> for Mutator<'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        let span = expression.span();
        if self.owners.contains(&span_key(span))
            && let Expression::StaticMemberExpression(member) = expression
        {
            let span = member.span;
            *expression = Expression::new_this_expression(span, &self.builder);
            return;
        }
        walk_mut::walk_expression(self, expression);
    }

    fn visit_new_expression(&mut self, new: &mut NewExpression<'a>) {
        if let Some(position) = self.new_arguments.get(&span_key(new.span)).copied() {
            if !matches!(
                new.arguments.get(position),
                Some(Argument::ThisExpression(_))
            ) {
                self.error.get_or_insert_with(|| {
                    anyhow::anyhow!("behaviour owner construction argument mismatch")
                });
                return;
            }
            let old = std::mem::replace(&mut new.arguments, Vec::new_in(&self.allocator));
            for (index, argument) in old.into_iter().enumerate() {
                if index != position {
                    new.arguments.push(argument);
                }
            }
        }
        walk_mut::walk_new_expression(self, new);
    }
}

fn record_owner_actions(
    classes: &[&Class<'_>],
    holders: &HashMap<SymbolId, Holder>,
    accepted: &HashSet<SymbolId>,
    actions: &[Action],
    checked: &mut CheckedSource,
) -> anyhow::Result<()> {
    let mut used_owner_members: HashSet<InstancePosition> = HashSet::default();
    for action in actions {
        used_owner_members.insert(InstancePosition::from_oxc(action.owner_property));
    }
    for holder in holders
        .values()
        .filter(|holder| accepted.contains(&holder.class))
    {
        if let Some(assigned) = &holder.declaration {
            used_owner_members.insert(InstancePosition::from_oxc(assigned.target_property));
        }
    }
    for holder in holders
        .values()
        .filter(|holder| accepted.contains(&holder.class))
    {
        let shape = crate::hir::ShapeId(holder.class_start);
        let field_ids = [
            holder
                .declaration
                .as_ref()
                .map_or(holder.parameter_binding, |assigned| assigned.field_key),
            holder.parameter_binding,
        ];
        for (position, target) in &checked.object_facts.object_field_references {
            if target.shape != shape
                || !field_ids.contains(&target.field)
                || used_owner_members.contains(position)
            {
                continue;
            }
            return Err(
                typeudon_frontend_registration::check::TypeScriptDiagnostics::with_span(
                    Some((position.offset, position.offset + holder.name.len() as u32)),
                    format!(
                        "type check failed: property `{}` is not a member of `{}`",
                        holder.name,
                        classes
                            .iter()
                            .find(|class| {
                                class.id.as_ref().and_then(|id| id.symbol_id.get())
                                    == Some(holder.class)
                            })
                            .and_then(|class| class.id.as_ref())
                            .map_or("<class>", |id| id.name.as_str()),
                    ),
                )
                .into(),
            );
        }
    }
    let owner_this = checked.object_facts.behaviour_shapes.clone();
    for action in actions {
        let owner_offset = SourceOffset(action.owner.start);
        match &action.kind {
            ActionKind::Field { member } => {
                let target = checked
                    .object_facts
                    .object_field_references
                    .get(&InstancePosition::from_oxc(member.start()))
                    .filter(|target| owner_this.contains(&target.shape))
                    .copied();
                let Some(target) = target else {
                    return Err(typeudon_hir::Unsupported::reject(
                        "a helper class that holds the behaviour which built it can only read and write the fields that behaviour declares, and call its methods",
                    ));
                };
                checked.erased.behaviour_owner_shapes.insert(target.shape);
                checked.erased.behaviour_owner_fields.insert(
                    SourceOffset(member.start()),
                    crate::hir::FieldId(target.field),
                );
                checked.erased.behaviour_owners.insert(owner_offset);
            }
            ActionKind::Call { member, call } => {
                let target = checked
                    .project_calls
                    .object_method_calls
                    .get(member)
                    .filter(|target| owner_this.contains(&target.shape))
                    .copied();
                let Some(target) = target else {
                    return Err(typeudon_hir::Unsupported::reject(
                        "a helper class that holds the behaviour which built it can only call the methods that behaviour declares",
                    ));
                };
                checked.erased.behaviour_owner_shapes.insert(target.shape);
                checked.project_calls.method_calls.insert(
                    Site::of_oxc_call_span(*call),
                    crate::hir::FunctionId(target.method),
                );
                checked.erased.behaviour_owners.insert(owner_offset);
            }
        }
    }
    Ok(())
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
) -> anyhow::Result<Erased> {
    let classes = top_level::classes(program).collect::<std::vec::Vec<_>>();
    let behaviour_classes: HashSet<SymbolId> = classes
        .iter()
        .filter_map(|class| {
            let id = class.id.as_ref()?;
            let shape = crate::hir::ShapeId(id.span.start);
            checked
                .object_facts
                .behaviour_shapes
                .contains(&shape)
                .then(|| id.symbol_id.get())
                .flatten()
        })
        .collect();
    let holders: HashMap<SymbolId, Holder> = classes
        .iter()
        .filter_map(|class| {
            let holder = holder(class, &behaviour_classes, &scoping)?;
            Some((holder.class, holder))
        })
        .collect();
    if holders.is_empty() {
        return Ok(Erased {
            scoping,
            rewritten: false,
        });
    }
    let mut finder = Finder {
        scoping: &scoping,
        holders: &holders,
        lexical: std::vec::Vec::new(),
        frames: std::vec::Vec::new(),
        pending: None,
        refused: HashSet::default(),
        constructions_refs: HashSet::default(),
        actions: std::vec::Vec::new(),
        constructions: std::vec::Vec::new(),
    };
    finder.visit_program(program);
    let Finder {
        mut refused,
        constructions_refs,
        actions,
        constructions,
        ..
    } = finder;
    for &class in holders.keys() {
        if scoping
            .get_resolved_reference_ids(class)
            .iter()
            .any(|id| scoping.get_reference(*id).is_value() && !constructions_refs.contains(id))
        {
            refused.insert(class);
        }
    }
    let accepted: HashSet<SymbolId> = holders
        .keys()
        .copied()
        .filter(|class| !refused.contains(class))
        .collect();
    let actions: std::vec::Vec<Action> = actions
        .into_iter()
        .filter(|action| accepted.contains(&action.class))
        .collect();
    let constructions: std::vec::Vec<Construction> = constructions
        .into_iter()
        .filter(|construction| accepted.contains(&construction.class))
        .collect();
    if accepted.is_empty() || (actions.is_empty() && constructions.is_empty()) {
        return Ok(Erased {
            scoping,
            rewritten: false,
        });
    }
    record_owner_actions(&classes, &holders, &accepted, &actions, checked)?;
    let roots = construction_roots::field_roots(&classes, &holders, &constructions, checked);
    let owners: HashSet<SpanKey> = actions
        .iter()
        .map(|action| span_key(action.owner))
        .collect();
    let new_arguments: HashMap<SpanKey, usize> = constructions
        .iter()
        .map(|construction| (span_key(construction.new), construction.position))
        .collect();
    let mut mutator = Mutator {
        allocator,
        builder: AstBuilder::new(allocator),
        owners,
        new_arguments,
        error: None,
    };
    mutator.visit_program(program);
    if let Some(error) = mutator.error {
        return Err(error);
    }
    // Erase the holder members from the lowering AST. The original program, which Node runs, is
    // kept for the reference outputs before this pass.
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let Some(id) = &class.id else { continue };
        let Some(symbol) = id.symbol_id.get() else {
            continue;
        };
        if !accepted.contains(&symbol) {
            continue;
        }
        let Some(holder) = holders.get(&symbol) else {
            continue;
        };
        let mut removed = std::vec::Vec::new();
        for member in &class.body.body {
            if let ClassElement::PropertyDefinition(field) = member
                && holder
                    .declaration
                    .as_ref()
                    .is_some_and(|assigned| assigned.field == field.span)
            {
                removed.push(field.span);
            }
        }
        class.body.body.retain(|member| match member {
            ClassElement::PropertyDefinition(field) => !removed.contains(&field.span),
            _ => true,
        });
        if let Some(assigned) = &holder.declaration {
            let owner_offset = SourceOffset(assigned.field_key);
            checked
                .object_facts
                .object_field_shapes
                .remove(&owner_offset);
            checked.object_facts.field_types.remove(&owner_offset);
            checked
                .object_facts
                .field_string_unions
                .remove(&owner_offset);
            checked.object_facts.zero_start_fields.remove(&owner_offset);
        }
        if let Some(constructor) = class.body.body.iter_mut().find_map(|member| match member {
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                Some(method)
            }
            _ => None,
        }) {
            if let Some(assigned) = &holder.declaration
                && let Some(body) = constructor.value.body.as_mut()
            {
                body.statements
                    .retain(|statement| statement.span() != assigned.statement);
            }
            if constructor
                .value
                .params
                .items
                .get(holder.position)
                .is_some()
            {
                let old =
                    std::mem::replace(&mut constructor.value.params.items, Vec::new_in(&allocator));
                for (index, item) in old.into_iter().enumerate() {
                    if index != holder.position {
                        constructor.value.params.items.push(item);
                    }
                }
            }
            if let Some(signature) = checked
                .project_calls
                .constructor_signatures
                .get_mut(&SourceOffset(holder.constructor_start))
                && holder.position < signature.parameters.len()
            {
                signature.parameters.remove(holder.position);
            }
        }
        let parameter_offset = SourceOffset(holder.parameter_binding);
        checked
            .object_facts
            .object_field_shapes
            .remove(&parameter_offset);
        checked.object_facts.field_types.remove(&parameter_offset);
        checked
            .object_facts
            .parameter_properties
            .remove(&parameter_offset);
        checked
            .locals
            .local_types
            .retain(|site, _| site.start() != holder.parameter_binding);
    }
    // Rebuild the scopes of the mutated AST for the passes that follow.
    let scoping = checked
        .argument_literals
        .rebuild_semantic(allocator, program)?;
    if !checked.erased.behaviour_owners.is_empty() {
        let early = before_events::may_run(program, checked, &roots).map_err(|path| {
            typeudon_hir::Unsupported::reject(format!(
                "a helper's call of the behaviour that built it could run before that behaviour's first event: {path}; a constructor, an initializer, a static block or a statement of the module leads to it, and Node reads a field declared further down as undefined there"
            ))
        })?;
        for (field, receipt) in early {
            checked.erased.early_owner_fields.insert(field, receipt);
        }
    }
    Ok(Erased {
        scoping,
        rewritten: true,
    })
}
