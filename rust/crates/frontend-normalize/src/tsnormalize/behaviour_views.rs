//! Forwarding objects for behaviours that pass their own `this` where an interface value is
//! expected. The planning check resolved each `this` site and the interface members; this pass
//! writes the forwarding classes and the facts the lowering reads for them, and replaces each
//! planned `this` with one instance of the class.
use super::*;
use crate::check::{
    BehaviourViewPlan, Bound, ForwardedField, InterfacePlan, MethodSignature, ObjectMethodTarget,
    ParameterSignature, ReturnKind,
};
use crate::hir::{
    FieldId, FunctionId, ReturnKind as HirReturnKind, ShapeId, ValueType, ViewId as HirViewId,
    ViewMemberId, ViewTarget as HirViewTarget,
};
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_span::{GetSpan, SourceType};
use std::collections::BTreeMap;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::spelled_names::SpelledNames;
use typeudon_frontend_registration::top_level;

/// Method parameter names by the start of the method's name. Why the names alone: the forwarding
/// method takes its signature from the facts, and the text written for it lies past the end of
/// the source, which a written literal type would be read from.
fn method_parameters(program: &Program<'_>) -> HashMap<u32, std::vec::Vec<String>> {
    let mut found = HashMap::default();
    for statement in &program.body {
        let Some(class) = top_level::declared_class(statement) else {
            continue;
        };
        for member in &class.body.body {
            let ClassElement::MethodDefinition(method) = member else {
                continue;
            };
            let PropertyKey::StaticIdentifier(name) = &method.key else {
                continue;
            };
            let names = method
                .value
                .params
                .items
                .iter()
                .filter_map(|parameter| match &parameter.pattern {
                    BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                    _ => None,
                })
                .collect();
            found.insert(name.span.start, names);
        }
    }
    found
}

fn fresh(spelled: &SpelledNames, stem: String) -> String {
    let mut name = stem;
    while spelled.contains(name.as_str()) {
        name.push('$');
    }
    name
}

#[derive(Clone)]
enum Replacement {
    /// `new Class(this)` for a `this` that runs once.
    New {
        class_name: String,
        new_span: Span,
        callee_span: Span,
    },
    /// `this.field` reading the forwarding field kept on the behaviour.
    Field {
        field: FieldId,
        member_span: Span,
        property_span: Span,
    },
}

struct Replacer<'a> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    sites: HashMap<u32, Replacement>,
}

impl<'a> VisitMut<'a> for Replacer<'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        let span = expression.span();
        if matches!(expression, Expression::ThisExpression(_))
            && let Some(replacement) = self.sites.get(&span.start).cloned()
        {
            let original = std::mem::replace(
                expression,
                Expression::new_null_literal(SPAN, &self.builder),
            );
            *expression = match replacement {
                Replacement::New {
                    class_name,
                    new_span,
                    callee_span,
                    ..
                } => {
                    let callee = Expression::new_identifier(
                        callee_span,
                        self.allocator.alloc_str(&class_name) as &str,
                        &self.builder,
                    );
                    let arguments = oxc_allocator::Vec::from_array_in(
                        [Argument::from(original)],
                        &self.builder,
                    );
                    Expression::new_new_expression(new_span, callee, None, arguments, &self.builder)
                }
                Replacement::Field {
                    member_span,
                    property_span,
                    ..
                } => Expression::new_static_member_expression(
                    member_span,
                    original,
                    IdentifierName::new(
                        property_span,
                        self.allocator.alloc_str("view$") as &str,
                        &self.builder,
                    ),
                    false,
                    &self.builder,
                ),
            };
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
}

/// The member `name` of every interface of the plan that has it: one forwarding method serves
/// them all.
fn view_member_sites(
    checked: &CheckedSource,
    interfaces: &[InterfacePlan],
    name: &str,
) -> std::vec::Vec<(HirViewId, ViewMemberId, MethodSignature)> {
    let site = |interface: &InterfacePlan| {
        let member = interface.members.get(name)?;
        let view = HirViewId(interface.view);
        let member_id = ViewMemberId(*member);
        let contract = checked
            .view_facts
            .views
            .get(&view)?
            .members
            .get(&member_id)?;
        let crate::hir::ViewMember::Method {
            parameters, result, ..
        } = contract
        else {
            return None;
        };
        let signature = MethodSignature {
            parameters: parameters
                .iter()
                .map(|ty| ParameterSignature {
                    ty: *ty,
                    stable_reference: false,
                    never: false,
                })
                .collect(),
            return_kind: match result {
                HirReturnKind::Void => ReturnKind::Void,
                HirReturnKind::Value(value) => ReturnKind::Value(*value),
            },
            never: false,
        };
        Some((view, member_id, signature))
    };
    interfaces.iter().filter_map(site).collect()
}

/// The forwarding methods of one field as the implementation of the property in every interface
/// of the plan that has it.
fn add_field_accessors(
    checked: &mut CheckedSource,
    interfaces: &[InterfacePlan],
    shape: ShapeId,
    (name, field): (&str, &ForwardedField),
    accessors: &BTreeMap<String, Accessors>,
    implementations: &mut HashMap<HirViewId, HashMap<ViewMemberId, HirViewTarget>>,
) {
    let Some(found) = accessors.get(name) else {
        return;
    };
    for interface in interfaces {
        let Some(&member) = interface.members.get(name) else {
            continue;
        };
        let (view, member) = (HirViewId(interface.view), ViewMemberId(member));
        let Some(crate::hir::ViewMember::Field { ty, set, .. }) = checked
            .view_facts
            .views
            .get(&view)
            .and_then(|facts| facts.members.get(&member))
        else {
            continue;
        };
        let (ty, writes) = (*ty, set.is_some());
        let getter = FunctionId(found.get.0);
        checked.project_calls.method_signatures.insert(
            SourceOffset(found.get.0),
            MethodSignature {
                parameters: std::vec![],
                return_kind: ReturnKind::Value(ty),
                never: false,
            },
        );
        let target_field = crate::check::ObjectFieldTarget {
            shape,
            field: field.field,
        };
        checked
            .object_facts
            .object_field_references
            .insert(InstancePosition::from_oxc(found.get.1), target_field);
        let mut target = HirViewTarget::Getter(getter);
        if let (true, Some((at, property))) = (writes, found.set) {
            checked.project_calls.method_signatures.insert(
                SourceOffset(at),
                MethodSignature {
                    parameters: std::vec![ParameterSignature {
                        ty,
                        stable_reference: false,
                        never: false,
                    }],
                    return_kind: ReturnKind::Void,
                    never: false,
                },
            );
            checked
                .object_facts
                .object_field_references
                .insert(InstancePosition::from_oxc(property), target_field);
            target = HirViewTarget::Accessors {
                getter,
                setter: FunctionId(at),
            };
        }
        implementations
            .entry(view)
            .or_default()
            .insert(member, target);
    }
}

/// Answers `'key' in view` for the forwarding class as for the behaviour it stands for, whether
/// or not the view forwards the member.
fn answer_key_tests(plan: &BehaviourViewPlan, shape: ShapeId, checked: &mut CheckedSource) {
    for test in checked.view_facts.view_tests.values_mut() {
        let Some((view, key)) = &test.asked else {
            continue;
        };
        let prototype =
            typeudon_frontend_registration::check::PROTOTYPE_KEYS.contains(&key.as_str());
        if plan.interfaces.iter().any(|i| HirViewId(i.view) == *view)
            && (plan.properties.contains(key) || prototype)
        {
            test.shapes.push(shape);
        }
    }
}

pub struct Generated {
    class_name: String,
    field: Option<String>,
}

/// A forwarding method: the start of its name and of the name of the behaviour property it reads
/// or writes.
type Accessor = (u32, u32);

struct Accessors {
    get: Accessor,
    set: Option<Accessor>,
}

/// The accessors of `class` for the fields of `plan`.
fn parsed_accessors(
    spelled: &SpelledNames,
    plan: &BehaviourViewPlan,
    class: &Class<'_>,
) -> BTreeMap<String, Accessors> {
    struct Property(Option<u32>);
    impl<'b> oxc_ast_visit::Visit<'b> for Property {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'b>) {
            if matches!(&member.object, Expression::StaticMemberExpression(owner)
                if matches!(owner.object, Expression::ThisExpression(_)))
            {
                self.0 = Some(member.property.span.start);
            }
            oxc_ast_visit::walk::walk_static_member_expression(self, member);
        }
    }
    let find = |wanted: String| {
        class.body.body.iter().find_map(|member| {
            let ClassElement::MethodDefinition(method) = member else {
                return None;
            };
            let PropertyKey::StaticIdentifier(name) = &method.key else {
                return None;
            };
            if name.name.as_str() != wanted {
                return None;
            }
            let mut property = Property(None);
            property.visit_method_definition(method);
            Some((name.span.start, property.0?))
        })
    };
    plan.fields
        .keys()
        .filter_map(|name| {
            let get = find(accessor_name(spelled, name, "get"))?;
            let set = find(accessor_name(spelled, name, "set"));
            Some((name.clone(), Accessors { get, set }))
        })
        .collect()
}

/// The forwarding method that reads or writes the field `name`.
fn accessor_name(spelled: &SpelledNames, name: &str, kind: &str) -> String {
    fresh(spelled, format!("{name}${kind}"))
}

struct ParsedClass<'a> {
    plan: usize,
    shape: ShapeId,
    constructor_start: u32,
    /// Each method's name offset and its forwarding call's property start and end.
    methods: BTreeMap<String, (u32, u32, u32)>,
    /// The forwarding methods of each field.
    accessors: BTreeMap<String, Accessors>,
    class: Option<oxc_allocator::Box<'a, Class<'a>>>,
}

type ParsedViewClasses<'a> = (
    std::vec::Vec<ParsedClass<'a>>,
    std::vec::Vec<(usize, Option<PropertyDefinition<'a>>, Span)>,
    std::vec::Vec<(usize, u32, Span)>,
    std::vec::Vec<Generated>,
    u32,
);

fn parse_view_classes<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    plans: &[BehaviourViewPlan],
    base: u32,
) -> anyhow::Result<ParsedViewClasses<'a>> {
    let methods = method_parameters(program);
    let spelled = SpelledNames::of(program);
    let mut text = " ".repeat(base as usize);
    struct Expect {
        plan: usize,
        field: bool,
    }
    let mut expect = std::vec::Vec::new();
    let mut generated = std::vec::Vec::new();
    for (index, plan) in plans.iter().enumerate() {
        let class_name = fresh(&spelled, format!("{}$view", plan.class_name));
        let owner = fresh(&spelled, "owner$".to_owned());
        let needs_field = !(plan.sites.len() == 1 && plan.sites[0].1);
        let field = needs_field.then(|| fresh(&spelled, "view$".to_owned()));
        if let Some(field) = &field {
            text.push_str("class ");
            text.push_str(&format!("__typeudon_view_holder_{index}"));
            text.push_str(" { private readonly ");
            text.push_str(field);
            text.push_str(": ");
            text.push_str(&class_name);
            text.push_str(" = new ");
            text.push_str(&class_name);
            text.push_str("(this); }\n");
            expect.push(Expect {
                plan: index,
                field: true,
            });
        }
        text.push_str("class ");
        text.push_str(&class_name);
        text.push_str(" implements ");
        text.push_str(
            &plan
                .interfaces
                .iter()
                .map(|interface| interface.name.as_str())
                .collect::<std::vec::Vec<_>>()
                .join(", "),
        );
        text.push_str(" { private readonly ");
        text.push_str(&owner);
        text.push_str(": ");
        text.push_str(&plan.class_name);
        text.push_str("; constructor(");
        text.push_str(&owner);
        text.push_str(": ");
        text.push_str(&plan.class_name);
        text.push_str(") { this.");
        text.push_str(&owner);
        text.push_str(" = ");
        text.push_str(&owner);
        text.push_str("; }");
        for (name, (method_at, void)) in &plan.members {
            let Some(names) = methods.get(method_at) else {
                continue;
            };
            text.push(' ');
            text.push_str(name);
            text.push('(');
            text.push_str(&names.join(", "));
            text.push(')');
            text.push_str(" { ");
            let call = format!("this.{owner}.{name}({})", names.join(", "));
            if *void {
                text.push_str(&call);
                text.push(';');
            } else {
                text.push_str("return ");
                text.push_str(&call);
                text.push(';');
            }
            text.push_str(" }");
        }
        for (name, field) in &plan.fields {
            let getter = accessor_name(&spelled, name, "get");
            text.push_str(&format!(" {getter}() {{ return this.{owner}.{name}; }}"));
            if !field.readonly {
                let setter = accessor_name(&spelled, name, "set");
                text.push_str(&format!(
                    " {setter}(value$) {{ this.{owner}.{name} = value$; }}"
                ));
            }
        }
        text.push_str(" }\n");
        expect.push(Expect {
            plan: index,
            field: false,
        });
        generated.push(Generated { class_name, field });
    }
    let text: &'a str = allocator.alloc_str(&text);
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(anyhow::anyhow!(
            "invalid generated behaviour view class: {}",
            typeudon_frontend_registration::location::diagnostic_messages(
                parsed.diagnostics.iter()
            )
        ));
    }
    let mut statements = parsed.program.body.into_iter();
    let mut parsed_classes: std::vec::Vec<ParsedClass<'a>> = std::vec::Vec::new();
    let mut parsed_fields: std::vec::Vec<(usize, Option<PropertyDefinition<'a>>, Span)> =
        std::vec::Vec::new();
    for item in expect {
        let statement = statements.next().expect("generated a view statement");
        if item.field {
            let Statement::ClassDeclaration(holder) = statement else {
                unreachable!("holder class was generated")
            };
            let mut holder = holder.unbox();
            let elements = std::mem::replace(&mut holder.body.body, Vec::new_in(&allocator));
            let field = elements
                .into_iter()
                .find_map(|member| match member {
                    ClassElement::PropertyDefinition(field) => Some(field.unbox()),
                    _ => None,
                })
                .expect("holder class holds the field");
            let new_span = match field.value.as_ref() {
                Some(Expression::NewExpression(new)) => new.span,
                _ => unreachable!("holder field builds the view"),
            };
            parsed_fields.push((item.plan, Some(field), new_span));
        } else {
            let Statement::ClassDeclaration(class) = statement else {
                unreachable!("view class was generated")
            };
            let shape = ShapeId(class.id.as_ref().expect("named class").span.start);
            let mut constructor_start = None;
            let mut methods = BTreeMap::new();
            for member in &class.body.body {
                let ClassElement::MethodDefinition(method) = member else {
                    continue;
                };
                let PropertyKey::StaticIdentifier(name) = &method.key else {
                    continue;
                };
                if method.kind == MethodDefinitionKind::Constructor {
                    constructor_start = Some(method.span.start);
                    continue;
                }
                let mut call_property = None;
                struct Calls {
                    name: String,
                    found: Option<(u32, u32)>,
                }
                impl<'b> oxc_ast_visit::Visit<'b> for Calls {
                    fn visit_call_expression(&mut self, call: &CallExpression<'b>) {
                        if self.found.is_none()
                            && let Expression::StaticMemberExpression(member) = &call.callee
                            && !member.optional
                            && let Expression::StaticMemberExpression(owner) = &member.object
                            && matches!(owner.object, Expression::ThisExpression(_))
                            && member.property.name.as_str() == self.name
                        {
                            self.found =
                                Some((member.property.span.start, member.property.span.end));
                        }
                        oxc_ast_visit::walk::walk_call_expression(self, call);
                    }
                }
                let mut calls = Calls {
                    name: name.name.to_string(),
                    found: None,
                };
                calls.visit_method_definition(method);
                if let Some(found) = calls.found {
                    call_property = Some(found);
                }
                let property = call_property.unwrap_or((0, 0));
                methods.insert(
                    name.name.to_string(),
                    (name.span.start, property.0, property.1),
                );
            }
            let constructor_start = constructor_start.expect("view class has a constructor");
            let accessors = parsed_accessors(&spelled, &plans[item.plan], &class);
            parsed_classes.push(ParsedClass {
                accessors,
                plan: item.plan,
                shape,
                constructor_start,
                methods,
                class: Some(class),
            });
        }
    }
    if statements.next().is_some() {
        unreachable!("no statement follows the generated views");
    }
    let field_infos: std::vec::Vec<(usize, u32, Span)> = parsed_fields
        .iter()
        .map(|(plan, field, new_span)| {
            let field_offset = match &field.as_ref().expect("field").key {
                PropertyKey::StaticIdentifier(name) => name.span.start,
                _ => 0,
            };
            (*plan, field_offset, *new_span)
        })
        .collect();
    let base_next = base + u32::try_from(text.len() - base as usize).unwrap_or(0) + 1;
    Ok((
        parsed_classes,
        parsed_fields,
        field_infos,
        generated,
        base_next,
    ))
}

/// Records the property each forwarding accessor serves, for the analysis of what can run before
/// a behaviour's first event.
fn record_accessor_properties(parsed_classes: &[ParsedClass<'_>], checked: &mut CheckedSource) {
    for parsed in parsed_classes {
        for (name, found) in &parsed.accessors {
            for (at, _) in std::iter::once(&found.get).chain(&found.set) {
                checked
                    .erased
                    .accessor_properties
                    .insert(SourceOffset(*at), name.clone());
            }
        }
    }
}

fn add_view_method_bindings(
    plans: &[BehaviourViewPlan],
    parsed_classes: &[ParsedClass<'_>],
    checked: &mut CheckedSource,
) {
    // The view methods are the interface implementations the check did not see: a name bound to
    // the behaviour's implementing method can also run the generated forwarding method, which calls
    // the behaviour and so can run before its first event.
    for parsed in parsed_classes {
        let plan = &plans[parsed.plan];
        for (name, (method_start, ..)) in &parsed.methods {
            let Some(&(behavior_method, _)) = plan.members.get(name) else {
                continue;
            };
            let target = Bound::Code(SourceOffset(behavior_method));
            let view = Bound::Code(SourceOffset(*method_start));
            for bound in checked.erased.bindings.values_mut() {
                if bound.contains(&target) && !bound.contains(&view) {
                    bound.push(view);
                }
            }
        }
    }
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
) -> anyhow::Result<Scoping> {
    let plans: std::vec::Vec<BehaviourViewPlan> = checked
        .behaviour_views
        .iter()
        .filter(|plan| !plan.sites.is_empty())
        .cloned()
        .collect();
    if plans.is_empty() {
        return Ok(scoping);
    }
    let base = checked.view_facts.next_synthetic;
    let (mut parsed_classes, mut parsed_fields, field_infos, generated, base_next) =
        parse_view_classes(allocator, program, &plans, base)?;
    // Replace the planned `this` sites first, while only the original program's nodes exist.
    let mut sites: HashMap<u32, Replacement> = HashMap::default();
    let mut next = base_next;
    let forward = |id: &mut u32, len: u32| {
        let span = Span::new(*id, *id + len);
        *id += len.max(1);
        span
    };
    for (index, plan) in plans.iter().enumerate() {
        let generated = &generated[index];
        let needs_field = generated.field.is_some();
        for &(at, once, _view) in &plan.sites {
            if !needs_field && once {
                let new_span = forward(&mut next, 2);
                let callee_span = forward(&mut next, 2);
                sites.insert(
                    at,
                    Replacement::New {
                        class_name: generated.class_name.clone(),
                        new_span,
                        callee_span,
                    },
                );
            } else {
                let member_span = forward(&mut next, 2);
                let property_span = forward(&mut next, 2);
                let field_offset = field_infos
                    .iter()
                    .find(|(plan_index, ..)| *plan_index == index)
                    .map(|(_, offset, _)| *offset)
                    .unwrap_or(0);
                sites.insert(
                    at,
                    Replacement::Field {
                        field: FieldId(field_offset),
                        member_span,
                        property_span,
                    },
                );
            }
        }
    }
    let replacement_sites = sites.clone();
    let mut replacer = Replacer {
        allocator,
        builder: AstBuilder::new(allocator),
        sites,
    };
    replacer.visit_program(program);
    // Fields go on the behaviour classes, before any of their own members.
    for (plan_index, field, ..) in &mut parsed_fields {
        let field = field.take().expect("field");
        let plan = &plans[*plan_index];
        let Some(class) = top_level::classes_mut(program).find(|class| {
            class
                .id
                .as_ref()
                .is_some_and(|id| id.span.start == plan.identity)
        }) else {
            return Err(anyhow::anyhow!(
                "behaviour view class `{}` is missing from the program",
                plan.class_name
            ));
        };
        let old = std::mem::replace(&mut class.body.body, Vec::new_in(&allocator));
        class.body.body.push(ClassElement::PropertyDefinition(
            oxc_allocator::Box::new_in(field, &allocator),
        ));
        for member in old {
            class.body.body.push(member);
        }
    }
    // Splice the generated forwarding classes after the imports.
    let at = program
        .body
        .iter()
        .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
        .count();
    let statements: std::vec::Vec<Statement<'a>> = parsed_classes
        .iter_mut()
        .map(|parsed| Statement::ClassDeclaration(parsed.class.take().expect("one parsed class")))
        .collect();
    let old = std::mem::replace(&mut program.body, Vec::new_in(&allocator));
    let mut combined = std::vec::Vec::new();
    let mut statements = statements.into_iter().peekable();
    for (index, statement) in old.into_iter().enumerate() {
        if index == at {
            combined.extend(statements.by_ref());
        }
        combined.push(statement);
    }
    combined.extend(statements);
    for statement in combined {
        program.body.push(statement);
    }
    add_view_method_bindings(&plans, &parsed_classes, checked);
    record_accessor_properties(&parsed_classes, checked);
    // Facts for the generated classes and fields.
    let constructor_signatures: HashMap<usize, (ShapeId, u32)> = parsed_classes
        .iter()
        .map(|parsed| (parsed.plan, (parsed.shape, parsed.constructor_start)))
        .collect();
    for parsed in &parsed_classes {
        let plan = &plans[parsed.plan];
        let (shape, constructor_start) = constructor_signatures[&parsed.plan];
        let objects = &mut checked.object_facts;
        objects.source_object_shapes.insert(shape);
        objects.source_constructed_shapes.insert(shape);
        objects.retained_object_shapes.insert(shape);
        checked.project_calls.constructor_signatures.insert(
            SourceOffset(constructor_start),
            MethodSignature {
                parameters: std::vec![ParameterSignature {
                    ty: ValueType::object(ShapeId(plan.identity)),
                    stable_reference: false,
                    never: false,
                }],
                return_kind: ReturnKind::Void,
                never: false,
            },
        );
        let mut implementations: HashMap<HirViewId, HashMap<ViewMemberId, HirViewTarget>> =
            HashMap::default();
        for (name, (method_start, call_prop_start, call_prop_end)) in &parsed.methods {
            let sites = view_member_sites(checked, &plan.interfaces, name);
            let Some(recorded) = sites.first().map(|(_, _, signature)| signature.clone()) else {
                continue;
            };
            checked
                .project_calls
                .method_signatures
                .insert(SourceOffset(*method_start), recorded.clone());
            // Why only the views with the recorded signature: one method has one ABI, and a view
            // with another cannot dispatch to it.
            for (view, member_id, _) in sites
                .into_iter()
                .filter(|(_, _, signature)| *signature == recorded)
            {
                implementations
                    .entry(view)
                    .or_default()
                    .insert(member_id, HirViewTarget::Method(FunctionId(*method_start)));
                if (*call_prop_start != 0 || *call_prop_end != 0)
                    && let Some(&(behavior_method, _)) = plan.members.get(name)
                {
                    checked.project_calls.object_method_calls.insert(
                        typeudon_frontend_registration::site::Site::of_name_span(
                            *call_prop_start,
                            *call_prop_end,
                        ),
                        ObjectMethodTarget {
                            shape: ShapeId(plan.identity),
                            method: behavior_method,
                        },
                    );
                }
            }
        }
        for (name, field) in &plan.fields {
            add_field_accessors(
                checked,
                &plan.interfaces,
                ShapeId(plan.identity),
                (name, field),
                &parsed.accessors,
                &mut implementations,
            );
        }
        for interface in &plan.interfaces {
            for &member in &interface.absent {
                implementations
                    .entry(HirViewId(interface.view))
                    .or_default()
                    .insert(ViewMemberId(member), HirViewTarget::Absent);
            }
        }
        for (view, targets) in implementations {
            if let Some(facts) = checked.view_facts.views.get_mut(&view) {
                facts.implementations.insert(shape, targets);
            }
        }
        answer_key_tests(plan, shape, checked);
    }
    for &(plan_index, field_offset, new_span) in &field_infos {
        let (shape, constructor_start) = constructor_signatures[&plan_index];
        checked
            .object_facts
            .object_field_shapes
            .insert(SourceOffset(field_offset), shape);
        checked
            .object_facts
            .object_new_shapes
            .insert(InstancePosition::from_oxc(new_span.start), shape);
        checked.project_calls.constructor_calls.insert(
            typeudon_frontend_registration::site::Site::of_oxc_new_span(new_span),
            FunctionId(constructor_start),
        );
    }
    for (plan_index, plan) in plans.iter().enumerate() {
        let (shape, constructor_start) = constructor_signatures[&plan_index];
        for &(at, _, view) in &plan.sites {
            match replacement_sites.get(&at) {
                Some(Replacement::New { new_span, .. }) => {
                    checked
                        .object_facts
                        .object_new_shapes
                        .insert(InstancePosition::from_oxc(new_span.start), shape);
                    checked.project_calls.constructor_calls.insert(
                        typeudon_frontend_registration::site::Site::of_oxc_new_span(*new_span),
                        FunctionId(constructor_start),
                    );
                    checked.view_facts.view_coercions.insert(
                        crate::check::SourceSpan {
                            start: new_span.start,
                            end: new_span.end,
                        },
                        HirViewId(view),
                    );
                }
                Some(Replacement::Field {
                    field, member_span, ..
                }) => {
                    checked.references.field_references.insert(
                        typeudon_frontend_registration::site::Site::synthetic(
                            member_span.start,
                            member_span.end,
                        ),
                        *field,
                    );
                    checked.view_facts.view_coercions.insert(
                        crate::check::SourceSpan {
                            start: member_span.start,
                            end: member_span.end,
                        },
                        HirViewId(view),
                    );
                }
                None => {}
            }
        }
    }
    checked.view_facts.next_synthetic = next;
    checked
        .argument_literals
        .rebuild_semantic(allocator, program)
}
