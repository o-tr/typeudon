//! The concrete receiver side of a write through a view: the same object
//! origin graph that answers aliases, arguments and collection reads. This
//! does not add a slot to any class which never declared the property.
use super::*;
use crate::check::member_writes::SelectedViewWrite;
use crate::check::value_flow::{self, HeldObjects, Object};
use crate::check::views::offset;
use crate::hir::{ViewMember, ViewTarget};
use crate::site::{Expr, Site};

fn possible_shapes(
    registration: &Registration<'_>,
    objects: HashSet<Object>,
    view: &crate::hir::View,
    member: crate::hir::ViewMemberId,
) -> Option<Vec<ShapeId>> {
    let mut selected = Vec::new();
    for object in objects {
        let Object::Instance(class) = object else {
            return None;
        };
        let before = selected.len();
        for &(_, _, shape) in registration
            .project
            .source_shapes
            .iter()
            .filter(|entry| entry.0 == class)
        {
            view.implementations.get(&shape)?.get(&member)?;
            selected.push(shape);
        }
        if selected.len() == before {
            return None;
        }
    }
    selected.sort_unstable();
    selected.dedup();
    (!selected.is_empty()).then_some(selected)
}

fn writable_shapes(
    registration: &Registration<'_>,
    view: &crate::hir::View,
    member: crate::hir::ViewMemberId,
    shapes: &[ShapeId],
) -> bool {
    !shapes.is_empty()
        && shapes.iter().all(|shape| {
            let target = &view.implementations[shape][&member];
            target.writable()
                && if let ViewTarget::Field(field) = target {
                    registration
                        .input
                        .fields
                        .iter()
                        .find(|entry| entry.1 == field.0)
                        .is_some_and(|(declaration, _)| {
                            !declaration
                                .modifier_flags()
                                .contains(ModifierFlags::Readonly)
                        })
                } else {
                    true
                }
        })
}

enum GuardSelection<'a> {
    DefinedMember,
    Listed {
        shapes: &'a [ShapeId],
        included: bool,
    },
}

/// Observe the existing exact member-presence condition or authored class-key
/// partition. The latter is already authenticated by the view-test owner;
/// its actual layout/key check is still consumed in lowering.
fn guard_selection<'a>(
    checker: &mut Checker,
    flow: P<tsrs_ast::FlowNode>,
    source: &str,
    checked: &'a CheckedSource,
    views: &super::super::views::Views,
    (view, member): (crate::hir::ViewId, crate::hir::ViewMemberId),
) -> Option<(P<Node>, GuardSelection<'a>)> {
    if let Some(access) = super::super::tested::present_operand(checker, flow)
        .and_then(|test| MemberAccess::of(test, source, &checked.literal_keys.computed_members))
        && let Ok(name) = offset(access.name(), source)
        && checked.view_facts.view_fields.get(&SourceOffset(name)) == Some(&(view, member))
    {
        return Some((access.expression(), GuardSelection::DefinedMember));
    }
    let (node, truth) = super::super::tested::condition_value(flow)?;
    let test = checked
        .view_facts
        .view_tests
        .get(&Site::<Expr>::of_tsrs_expr(source, node)?)?;
    let (asked, key) = test.asked.as_ref()?;
    if *asked != view
        || test.operand != super::super::view_tests::Operand::InRight
        || views.by_name.get(&(*asked, key.clone())) != Some(&member)
    {
        return None;
    }
    // This original node was registered as an `InRight` operand by ViewTest.
    Some((
        node.as_binary_expression().right(),
        GuardSelection::Listed {
            shapes: &test.shapes,
            included: truth != test.negate,
        },
    ))
}

/// A guard establishes only that this exact member of the same actual
/// receiver produced a defined value. A missing class member always supplies
/// undefined, so those layouts are excluded; a getter-only target still is
/// not a writable one. No truth value is inferred for any remaining layout.
fn guarded_shapes(
    registration: &mut Registration<'_>,
    held: &mut HeldObjects,
    expression: P<Node>,
    view: crate::hir::ViewId,
    member: crate::hir::ViewMemberId,
    mut shapes: Vec<ShapeId>,
) -> Option<Vec<ShapeId>> {
    let symbol = super::super::shared_writes::flow::whole::stable_read_binding(
        registration.checker,
        &registration.input.nodes,
        &mut held.names,
        expression,
    )?;
    let source = registration.input.text;
    let checked = &*registration.checked;
    let assigned = registration.input.assigned(registration.checker);
    let code = &registration.code;
    let library = &registration.host.library;
    let array_targets = registration.host.core.array_targets;
    let inert = |checker: &mut Checker, node| code.runs_none(checker, node, array_targets, library);
    let authority = super::flow_conditions::FlowAuthority {
        assigned,
        inert: &inert,
    };
    let mut selected_guard = None;
    let views = &registration.project.views;
    // Only condition edges; a join, call or assignment outside the actual
    // condition path does not carry the storage authorization.
    super::flow_conditions::preceding_matching_condition(
        registration.checker,
        expression.flow_node()?,
        symbol,
        &authority,
        |checker, flow| {
            let Some((receiver, guard)) =
                guard_selection(checker, flow, source, checked, views, (view, member))
            else {
                return false;
            };
            let receiver = tsrs_ast::skip_parentheses(receiver);
            if checker.symbol_at(receiver) != Some(symbol)
                || value_flow::running_code(receiver) != value_flow::running_code(expression)
            {
                return false;
            }
            selected_guard = Some(guard);
            true
        },
        |_, _, _| None,
    )?;
    let facts = &registration.checked.view_facts.views[&view];
    match selected_guard? {
        GuardSelection::DefinedMember => {
            shapes.retain(|shape| facts.implementations[shape][&member] != ViewTarget::Absent)
        }
        GuardSelection::Listed {
            shapes: listed,
            included,
        } => shapes.retain(|shape| listed.contains(shape) == included),
    }
    writable_shapes(registration, facts, member, &shapes).then_some(shapes)
}

pub(super) fn register(registration: &mut Registration<'_>) {
    // Views whose class tables are completed only during lowering do not
    // expose immutable actual target identities here. Keep those typed.
    let mut blocked = HashSet::default();
    for (&view, facts) in &registration.checked.view_facts.views {
        if registration
            .checked
            .view_facts
            .class_views
            .contains_key(&view)
        {
            continue;
        }
        for (&member, definition) in &facts.members {
            if matches!(definition, ViewMember::Field { set: Some(_), .. })
                && facts.write_blocker(member).is_some()
            {
                blocked.insert((view, member));
            }
        }
    }
    if blocked.is_empty() {
        return;
    }
    let source = registration.input.text;
    let mut candidates = Vec::new();
    for &node in &registration.input.registered_nodes {
        let Some(access) = MemberAccess::of(
            node,
            source,
            &registration.checked.literal_keys.computed_members,
        ) else {
            continue;
        };
        if !value_flow::accessed(node).1 {
            continue;
        }
        let (Some(site), Some(receiver), Ok(name)) = (
            Site::<Expr>::of_tsrs_expr(source, node),
            Site::<Expr>::of_tsrs_expr(source, access.expression()),
            offset(access.name(), source),
        ) else {
            continue;
        };
        let Some(&(view, member)) = registration
            .checked
            .view_facts
            .view_fields
            .get(&SourceOffset(name))
        else {
            continue;
        };
        if !blocked.contains(&(view, member)) {
            continue;
        }
        candidates.push((site, receiver, access.expression(), view, member));
    }
    if candidates.is_empty() {
        return;
    }
    let mut held = HeldObjects::with_behaviour_storage(
        registration.checker,
        &registration.input.nodes,
        source,
        &registration.checked.object_facts,
        &registration.input.fields,
        &registration.checked.project_calls,
    );
    for (site, receiver, expression, view, member) in candidates {
        let Some(objects) = held.of(registration.checker, &registration.input.nodes, expression)
        else {
            continue;
        };
        let facts = &registration.checked.view_facts.views[&view];
        let Some(shapes) = possible_shapes(registration, objects, facts, member) else {
            continue;
        };
        let shapes = if writable_shapes(registration, facts, member, &shapes) {
            shapes
        } else {
            let Some(shapes) =
                guarded_shapes(registration, &mut held, expression, view, member, shapes)
            else {
                continue;
            };
            shapes
        };
        registration.checked.view_facts.selected_writes.insert(
            site,
            SelectedViewWrite {
                view,
                member,
                receiver,
                shapes,
            },
        );
    }
}
