//! Planning and refusals for `@SubBehaviour` fields of helper classes: the owner gains one
//! exported slot per handle of the helper's field path, and the helper receives the handles
//! through its constructor. The normalization layer writes the slots and constructor on the
//! checked AST and records the facts the lowering reads.
use super::*;
use crate::spelled_names::SpelledNames;
use crate::syntax_effects::is_constant;
use oxc_ast::ast::*;
use oxc_semantic::{ReferenceId, Scoping, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{HashMap, HashSet};
use typeudon_semantics::property_name::property_name;

const SITE: &str = "a helper class that holds a @SubBehaviour field has to be built by a \
    `private readonly h = new Helper()` field of a behaviour or of another such helper: a \
    sub-behaviour is attached to the owner when the program is imported, so a helper made in a \
    loop, a function, an array, a constructor, a static or at module level, or used as a value in \
    any other way, has no component to hold";

/// The owner slots and helper constructors planned for the `@SubBehaviour` fields of the program.
#[derive(Clone, Default)]
pub struct SubBehaviourHelpersPlan {
    /// The authenticated `SubBehaviour` decorator binding name written on generated owner slots.
    pub marker: String,
    pub helpers: Vec<SubBehaviourHelperPlan>,
    pub owners: Vec<SubBehaviourOwnerPlan>,
    /// owner -> exported slot -> original field path and declaring helper's constructor key.
    pub paths: HashMap<String, HashMap<String, ProjectedSubBehaviourSlot>>,
}

#[derive(Clone)]
pub struct ProjectedSubBehaviourSlot {
    pub path: Vec<String>,
    pub constructor_key: String,
}

#[derive(Clone)]
pub struct SubBehaviourHelperPlan {
    /// The offset of the class's name, which is its `ShapeId` identity.
    pub class_id: u32,
    /// The existing constructor's start offset, or `None` when the stage writes one.
    pub constructor_start: Option<u32>,
    pub parts: Vec<SubBehaviourPartPlan>,
    pub params: Vec<SubBehaviourParamPlan>,
    pub statements: Vec<SubBehaviourStatementPlan>,
}

#[derive(Clone)]
pub struct SubBehaviourParamPlan {
    pub name: String,
    pub ty: String,
    pub handle_type: ValueType,
}

#[derive(Clone)]
pub enum SubBehaviourStatementPlan {
    Own {
        field_name: String,
        field_key: u32,
        param: String,
    },
    Nested {
        field_name: String,
        field_key: u32,
        class_name: String,
        target_class_id: u32,
        args: Vec<String>,
    },
}

#[derive(Clone)]
pub enum SubBehaviourPartPlan {
    Own {
        field_key: u32,
    },
    Nested {
        field_key: u32,
        class_name: String,
        annotated: bool,
    },
}

#[derive(Clone)]
pub struct SubBehaviourOwnerPlan {
    pub owner_class_id: u32,
    pub owner_name: String,
    pub site_field_key: u32,
    pub target_class_id: u32,
    pub slots: Vec<SubBehaviourSlotPlan>,
}

#[derive(Clone)]
pub struct SubBehaviourSlotPlan {
    pub name: String,
    pub ty: String,
    pub handle_type: ValueType,
}

impl SubBehaviourHelpersPlan {
    /// Resolve helper entries once, while the linked field identities are still available.
    /// Direct entries use the complete field name, even if it contains the ABI separator.
    pub fn programs(
        &self,
        entry: Option<&str>,
        programs: &[(String, String, String)],
    ) -> Vec<(String, String, String)> {
        let Some(paths) = entry.and_then(|name| self.paths.get(name)) else {
            return programs.to_vec();
        };
        let mut projections = HashMap::<String, std::vec::Vec<&String>>::new();
        for (slot, origin) in paths {
            projections
                .entry(origin.constructor_key.clone())
                .or_default()
                .push(slot);
        }
        let mut resolved = Vec::new();
        for (field, class, program) in programs {
            if let Some(slots) = projections.get(field) {
                for &slot in slots {
                    resolved.push((slot.clone(), class.clone(), program.clone()));
                }
            } else if !paths.contains_key(field) {
                // A direct entry in a different class must not shadow a helper slot.
                resolved.push((field.clone(), class.clone(), program.clone()));
            }
        }
        resolved
    }
}

fn refuse(message: &str) -> anyhow::Error {
    typeudon_hir::Unsupported::reject(message.to_owned())
}

/// A field of a helper that holds one behaviour handle, or builds a helper.
enum Part {
    Own {
        name: String,
        ty: String,
        field_key: u32,
        value_type: ValueType,
    },
    Nested {
        name: String,
        class: SymbolId,
        class_name: String,
        field_start: u32,
        field_key: u32,
        annotated: bool,
        target_class_id: u32,
    },
}

struct Helper {
    parts: std::vec::Vec<Part>,
    constructor: Option<Constructor>,
    initializers: std::vec::Vec<(u32, bool)>,
}

struct Constructor {
    start: u32,
    parameterless: bool,
}

/// One handle: the path of field names below the helper and the text of the handle's type.
#[derive(Clone)]
struct Leaf {
    owner: SymbolId,
    owner_name: String,
    field_name: String,
    path: std::vec::Vec<String>,
    ty: String,
    value_type: ValueType,
}

struct SiteInfo {
    field_key: u32,
    name: String,
    target: SymbolId,
}

pub(super) fn plan(
    source: &str,
    checked: &CheckedSource,
) -> Result<Option<SubBehaviourHelpersPlan>> {
    if !crate::spelled_names::may_spell(source, "SubBehaviour")
        || !crate::spelled_names::may_spell(source, "null")
    {
        return Ok(None);
    }
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return Ok(None);
        };
        let Some(scoping) = syntax.scoping() else {
            return Ok(None);
        };
        run(source, &syntax.program, scoping, checked)
    })
}

fn text(source: &str, span: Span) -> String {
    source[span.start as usize..span.end as usize].to_owned()
}

fn host_reference(expression: &Expression<'_>, checked: &CheckedSource) -> Option<HostSymbol> {
    let Expression::Identifier(id) = expression else {
        return None;
    };
    checked
        .references
        .host_references
        .get(&crate::site::Site::of_oxc_ident(id))
        .copied()
}

fn is_sub_behaviour_decorator(decorator: &Decorator<'_>, checked: &CheckedSource) -> bool {
    host_reference(&decorator.expression, checked) == Some(HostSymbol::SubBehaviour)
}

/// `new X()` with a plain identifier and nothing in the parentheses.
fn bare_new<'p, 'a>(value: &'p Expression<'a>) -> Option<(&'p IdentifierReference<'a>, Span)> {
    match value {
        Expression::NewExpression(new)
            if new.arguments.is_empty() && new.type_arguments.is_none() =>
        {
            match &new.callee {
                Expression::Identifier(callee) => Some((callee, new.span)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn field_value_type(checked: &CheckedSource, key_start: u32) -> Option<ValueType> {
    let offset = SourceOffset(key_start);
    checked
        .object_facts
        .field_types
        .get(&offset)
        .copied()
        .or_else(|| {
            checked
                .object_facts
                .object_field_shapes
                .get(&offset)
                .map(|shape| ValueType::object(*shape))
        })
}

fn run(
    source: &str,
    program: &Program<'_>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> Result<Option<SubBehaviourHelpersPlan>> {
    let all = crate::top_level::classes(program).collect::<std::vec::Vec<_>>();
    let mut behaviour_classes: std::vec::Vec<&Class<'_>> = std::vec::Vec::new();
    let mut plain: HashMap<SymbolId, &Class<'_>> = HashMap::default();
    for class in &all {
        let Some(id) = class.id.as_ref() else {
            continue;
        };
        if checked
            .object_facts
            .written_behaviours
            .contains_key(&SourceOffset(id.span.start))
        {
            behaviour_classes.push(class);
        } else if class.decorators.is_empty() && class.heritage.is_none() {
            plain.insert(id.symbol_id(), class);
        }
    }
    let mut helpers: HashMap<SymbolId, Helper> = HashMap::default();
    let mut found = false;
    let mut markers: std::vec::Vec<String> = std::vec::Vec::new();
    for (id, class) in &plain {
        let helper = read_helper(class, &plain, scoping, source, checked, &mut markers);
        found |= helper
            .parts
            .iter()
            .any(|part| matches!(part, Part::Own { .. }));
        helpers.insert(*id, helper);
    }
    if !found {
        return Ok(None);
    }
    let Some(marker) = markers.into_iter().min() else {
        return Ok(None);
    };
    let mut memo: HashMap<SymbolId, std::vec::Vec<Leaf>> = HashMap::default();
    for id in helpers.keys() {
        leaves(*id, &helpers, &plain, &mut memo, &mut std::vec::Vec::new())?;
    }
    // A helper carries handles when a part is one, or builds a helper that does.
    let mut carrying: std::vec::Vec<SymbolId> = memo
        .iter()
        .filter(|(_, leaves)| !leaves.is_empty())
        .map(|(id, _)| *id)
        .collect();
    carrying.sort_by_key(|id| plain[id].id.as_ref().map_or(u32::MAX, |id| id.span.start));
    let carrying_set: HashSet<SymbolId> = carrying.iter().copied().collect();
    let mut containers: std::vec::Vec<(&Class<'_>, bool)> = behaviour_classes
        .iter()
        .map(|class| (*class, false))
        .collect();
    containers.extend(carrying.iter().map(|id| (plain[id], true)));
    let (paths, owners, accepted) =
        plan_owners(&containers, &plain, &memo, &carrying_set, scoping)?;
    let helper_plans = plan_helpers(
        &carrying, &plain, &helpers, &memo, scoping, program, &accepted,
    )?;
    Ok(Some(SubBehaviourHelpersPlan {
        marker,
        helpers: helper_plans,
        owners,
        paths,
    }))
}

type OwnerPlans = (
    HashMap<String, HashMap<String, ProjectedSubBehaviourSlot>>,
    std::vec::Vec<SubBehaviourOwnerPlan>,
    HashSet<ReferenceId>,
);

fn plan_owners<'p, 'a>(
    containers: &[(&'p Class<'a>, bool)],
    plain: &HashMap<SymbolId, &'p Class<'a>>,
    memo: &HashMap<SymbolId, std::vec::Vec<Leaf>>,
    carrying: &HashSet<SymbolId>,
    scoping: &Scoping,
) -> Result<OwnerPlans> {
    let mut accepted: HashSet<ReferenceId> = HashSet::default();
    let mut paths: HashMap<String, HashMap<String, ProjectedSubBehaviourSlot>> = HashMap::default();
    let mut owners: std::vec::Vec<SubBehaviourOwnerPlan> = std::vec::Vec::new();
    for (class, is_helper) in containers {
        let mut sites: std::vec::Vec<SiteInfo> = std::vec::Vec::new();
        for member in &class.body.body {
            let ClassElement::PropertyDefinition(field) = member else {
                continue;
            };
            if !field.decorators.is_empty() {
                continue;
            }
            let Some((callee, _new_span)) = field.value.as_ref().and_then(bare_new) else {
                continue;
            };
            let Some(target) = scoping.get_reference(callee.reference_id()).symbol_id() else {
                continue;
            };
            if !carrying.contains(&target) {
                continue;
            }
            site_shape(field, callee)?;
            accepted.insert(callee.reference_id());
            let name = property_name(&field.key)
                .map(std::borrow::Cow::into_owned)
                .ok_or_else(|| refuse(SITE))?;
            let field_key = field.key.span().start;
            sites.push(SiteInfo {
                field_key,
                name,
                target,
            });
        }
        if *is_helper || sites.is_empty() {
            // The sites of a helper are rewritten with the helper (`helper_edits`).
            continue;
        }
        let taken: std::vec::Vec<String> = class
            .body
            .body
            .iter()
            .filter_map(|member| match member {
                ClassElement::PropertyDefinition(field) => {
                    property_name(&field.key).map(std::borrow::Cow::into_owned)
                }
                ClassElement::MethodDefinition(method) => {
                    property_name(&method.key).map(std::borrow::Cow::into_owned)
                }
                _ => None,
            })
            .collect();
        let mut slots = HashMap::<String, ProjectedSubBehaviourSlot>::new();
        let mut site_slots: std::vec::Vec<std::vec::Vec<SubBehaviourSlotPlan>> =
            std::vec::Vec::new();
        for site in &sites {
            let mut slots_here: std::vec::Vec<SubBehaviourSlotPlan> = std::vec::Vec::new();
            for leaf in &memo[&site.target] {
                let mut path = std::vec![site.name.clone()];
                path.extend(leaf.path.iter().cloned());
                let slot = path.join("__");
                if let Some(other) = slots.get(&slot) {
                    return Err(refuse(&format!(
                        "sub-behaviour paths `{}` and `{}` need the same exported slot `{slot}`",
                        other.path.join("."),
                        path.join(".")
                    )));
                }
                let constructor_key =
                    crate::shared::helper_program_key(&leaf.owner_name, &leaf.field_name);
                slots.insert(
                    slot.clone(),
                    ProjectedSubBehaviourSlot {
                        path,
                        constructor_key,
                    },
                );
                if taken.contains(&slot) {
                    return Err(refuse(&format!(
                        "the member `{slot}` has the name of the slot that a sub-behaviour of \
                         `{}` needs",
                        site.name
                    )));
                }
                slots_here.push(SubBehaviourSlotPlan {
                    name: slot,
                    ty: leaf.ty.clone(),
                    handle_type: leaf.value_type,
                });
            }
            site_slots.push(slots_here);
        }
        let owner_class_id = class.id.as_ref().expect("behaviour is named").span.start;
        let owner_name = class
            .id
            .as_ref()
            .expect("behaviour is named")
            .name
            .to_string();
        for (site, slots_here) in sites.iter().zip(site_slots) {
            let target_class_id = plain[&site.target]
                .id
                .as_ref()
                .expect("a linked helper is a named declaration")
                .span
                .start;
            owners.push(SubBehaviourOwnerPlan {
                owner_class_id,
                owner_name: owner_name.clone(),
                site_field_key: site.field_key,
                target_class_id,
                slots: slots_here,
            });
        }
        if let Some(id) = &class.id {
            paths.insert(id.name.to_string(), slots);
        }
    }
    Ok((paths, owners, accepted))
}

fn plan_helpers<'a>(
    carrying: &[SymbolId],
    plain: &HashMap<SymbolId, &Class<'a>>,
    helpers: &HashMap<SymbolId, Helper>,
    memo: &HashMap<SymbolId, std::vec::Vec<Leaf>>,
    scoping: &Scoping,
    program: &Program<'a>,
    accepted: &HashSet<ReferenceId>,
) -> Result<std::vec::Vec<SubBehaviourHelperPlan>> {
    let spelled = SpelledNames::of(program);
    let mut helper_plans: std::vec::Vec<SubBehaviourHelperPlan> = std::vec::Vec::new();
    for id in carrying {
        let symbol = plain[id]
            .id
            .as_ref()
            .map(|id| id.symbol_id())
            .unwrap_or(*id);
        if scoping
            .get_resolved_reference_ids(symbol)
            .iter()
            .any(|reference| {
                scoping.get_reference(*reference).is_value() && !accepted.contains(reference)
            })
        {
            return Err(refuse(SITE));
        }
        let helper = &helpers[id];
        let mut next_handle = 0usize;
        let mut fresh_handle = || loop {
            let candidate = format!("__typeudon_sub_handle_{next_handle}");
            next_handle += 1;
            if !spelled.contains(&candidate) {
                break candidate;
            }
        };
        let mut params: std::vec::Vec<SubBehaviourParamPlan> = std::vec::Vec::new();
        let mut statements: std::vec::Vec<SubBehaviourStatementPlan> = std::vec::Vec::new();
        let mut parts: std::vec::Vec<SubBehaviourPartPlan> = std::vec::Vec::new();
        let mut first_built = None;
        let mut moved: std::vec::Vec<u32> = std::vec::Vec::new();
        for part in &helper.parts {
            match part {
                Part::Own {
                    name,
                    ty,
                    field_key,
                    value_type,
                    ..
                } => {
                    let parameter = fresh_handle();
                    params.push(SubBehaviourParamPlan {
                        name: parameter.clone(),
                        ty: ty.clone(),
                        handle_type: *value_type,
                    });
                    statements.push(SubBehaviourStatementPlan::Own {
                        field_name: name.clone(),
                        field_key: *field_key,
                        param: parameter,
                    });
                    parts.push(SubBehaviourPartPlan::Own {
                        field_key: *field_key,
                    });
                }
                Part::Nested {
                    name,
                    class,
                    class_name,
                    field_start,
                    field_key,
                    annotated,
                    target_class_id,
                } => {
                    if memo[class].is_empty() {
                        continue;
                    }
                    first_built.get_or_insert(*field_start);
                    moved.push(*field_start);
                    let mut arguments = std::vec::Vec::new();
                    for leaf in &memo[class] {
                        let parameter = fresh_handle();
                        params.push(SubBehaviourParamPlan {
                            name: parameter.clone(),
                            ty: leaf.ty.clone(),
                            handle_type: leaf.value_type,
                        });
                        arguments.push(parameter);
                    }
                    statements.push(SubBehaviourStatementPlan::Nested {
                        field_name: name.clone(),
                        field_key: *field_key,
                        class_name: class_name.clone(),
                        target_class_id: *target_class_id,
                        args: arguments,
                    });
                    parts.push(SubBehaviourPartPlan::Nested {
                        field_key: *field_key,
                        class_name: class_name.clone(),
                        annotated: *annotated,
                    });
                }
            }
        }
        if let Some(first) = first_built
            && helper
                .initializers
                .iter()
                .any(|(start, quiet)| *start > first && !quiet && !moved.contains(start))
        {
            return Err(refuse(
                "a helper that builds another helper holding a @SubBehaviour field builds it in its \
                 constructor, after the initializers of its other fields, so a field declared after it \
                 may only have a literal initializer (a plain helper built after it would also run before it)",
            ));
        }
        if params.is_empty() {
            continue;
        }
        let constructor_start = match &helper.constructor {
            Some(constructor) => {
                if !constructor.parameterless {
                    return Err(refuse(
                        "the constructor of a helper class that holds a @SubBehaviour field takes no \
                         parameters: its handles are the constructor's parameters",
                    ));
                }
                Some(constructor.start)
            }
            None => None,
        };
        let class_id = plain[id]
            .id
            .as_ref()
            .expect("a linked helper is a named declaration")
            .span
            .start;
        helper_plans.push(SubBehaviourHelperPlan {
            class_id,
            constructor_start,
            parts,
            params,
            statements,
        });
    }
    Ok(helper_plans)
}

fn read_helper(
    class: &Class<'_>,
    plain: &HashMap<SymbolId, &Class<'_>>,
    scoping: &Scoping,
    source: &str,
    checked: &CheckedSource,
    markers: &mut std::vec::Vec<String>,
) -> Helper {
    let mut parts = std::vec::Vec::new();
    let mut initializers = std::vec::Vec::new();
    let mut constructor = None;
    for member in &class.body.body {
        match member {
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                constructor = Some(Constructor {
                    start: method.span.start,
                    parameterless: method.value.params.items.is_empty()
                        && method.value.params.rest.is_none(),
                });
            }
            ClassElement::PropertyDefinition(field) => {
                let quiet = field.value.as_ref().is_none_or(is_constant);
                if !field.r#static {
                    initializers.push((field.span.start, quiet));
                }
                let PropertyKey::StaticIdentifier(key) = &field.key else {
                    continue;
                };
                let name = key.name.to_string();
                let marker_name = field.decorators.iter().find_map(|decorator| {
                    if !is_sub_behaviour_decorator(decorator, checked) {
                        return None;
                    }
                    match &decorator.expression {
                        Expression::Identifier(id) => Some(id.name.to_string()),
                        _ => None,
                    }
                });
                let marked = marker_name.is_some();
                if let Some(marker_name) = marker_name {
                    markers.push(marker_name);
                }
                let placeholder = matches!(&field.value,
                    Some(Expression::TSNonNullExpression(inner))
                        if matches!(inner.expression, Expression::NullLiteral(_)));
                if marked
                    && placeholder
                    && let Some(annotation) = &field.type_annotation
                {
                    let field_key = key.span.start;
                    let ty = text(source, annotation.type_annotation.span());
                    let value_type =
                        field_value_type(checked, field_key).unwrap_or(ValueType::UNKNOWN);
                    parts.push(Part::Own {
                        name,
                        ty,
                        field_key,
                        value_type,
                    });
                    continue;
                }
                let built = field
                    .decorators
                    .is_empty()
                    .then(|| field.value.as_ref().and_then(bare_new))
                    .flatten()
                    .and_then(|(callee, _)| {
                        let target = scoping.get_reference(callee.reference_id()).symbol_id()?;
                        let target_class = plain.get(&target)?;
                        let target_class_id = target_class.id.as_ref()?.span.start;
                        Some((target, callee.name.to_string(), target_class_id))
                    });
                if let Some((target, class_name, target_class_id)) = built {
                    parts.push(Part::Nested {
                        name,
                        class: target,
                        class_name,
                        field_start: field.span.start,
                        field_key: key.span.start,
                        annotated: field.type_annotation.is_some(),
                        target_class_id,
                    });
                }
            }
            _ => {}
        }
    }
    Helper {
        parts,
        constructor,
        initializers,
    }
}

/// The shape of a field that builds a helper at a static site.
fn site_shape(field: &PropertyDefinition<'_>, callee: &IdentifierReference<'_>) -> Result<()> {
    let annotated = field.type_annotation.as_ref().is_none_or(|annotation| {
        matches!(&annotation.type_annotation,
            TSType::TSTypeReference(reference)
                if reference.type_arguments.is_none()
                    && matches!(&reference.type_name,
                        TSTypeName::IdentifierReference(name) if name.name == callee.name))
    });
    if field.r#static
        || field.computed
        || field.definite
        || field.optional
        || !field.readonly
        || !matches!(field.accessibility, Some(TSAccessibility::Private))
        || !matches!(field.key, PropertyKey::StaticIdentifier(_))
        || !annotated
    {
        return Err(refuse(SITE));
    }
    Ok(())
}

/// The handles of a helper, in the order of its fields.
fn leaves(
    class: SymbolId,
    helpers: &HashMap<SymbolId, Helper>,
    plain: &HashMap<SymbolId, &Class<'_>>,
    memo: &mut HashMap<SymbolId, std::vec::Vec<Leaf>>,
    building: &mut std::vec::Vec<SymbolId>,
) -> Result<()> {
    if memo.contains_key(&class) {
        return Ok(());
    }
    if building.contains(&class) {
        return Err(refuse(
            "a helper class that holds a @SubBehaviour field builds itself through its fields: \
             the sub-behaviours of an owner form a tree fixed at compile time",
        ));
    }
    building.push(class);
    let owner_name = plain[&class]
        .id
        .as_ref()
        .map(|id| id.name.to_string())
        .unwrap_or_default();
    let mut found = std::vec::Vec::new();
    for part in &helpers[&class].parts {
        match part {
            Part::Own {
                name,
                ty,
                value_type,
                ..
            } => found.push(Leaf {
                owner: class,
                owner_name: owner_name.clone(),
                field_name: name.clone(),
                path: std::vec![name.clone()],
                ty: ty.clone(),
                value_type: *value_type,
            }),
            Part::Nested { name, class, .. } => {
                leaves(*class, helpers, plain, memo, building)?;
                for leaf in &memo[class] {
                    let mut path = std::vec![name.clone()];
                    path.extend(leaf.path.iter().cloned());
                    found.push(Leaf {
                        owner: leaf.owner,
                        owner_name: leaf.owner_name.clone(),
                        field_name: leaf.field_name.clone(),
                        path,
                        ty: leaf.ty.clone(),
                        value_type: leaf.value_type,
                    });
                }
            }
        }
    }
    building.pop();
    memo.insert(class, found);
    Ok(())
}
