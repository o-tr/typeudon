//! Authenticated instance-field roots for a helper's erased-owner constructor.
use super::*;
use crate::check::{Bound, EarlyOwnerField};
use crate::hir::{FieldId, FunctionId, ShapeId};

/// By actual constructor declaration: the field, its enclosing behaviour and helper shape.
pub(super) type Roots = HashMap<u32, Root>;

pub(super) struct Root {
    pub(super) fields: HashMap<FieldId, RootField>,
    /// Ordinary owning-behaviour methods which contain the actual checked
    /// constructions not directly in a field initializer.
    pub(super) constructing_methods: HashSet<u32>,
    /// Actual leading body statements that run before the owner is installed,
    /// after the unique erased owner assignment has been removed.
    pub(super) before_owner: usize,
}

pub(super) struct RootField {
    pub(super) receipt: EarlyOwnerField,
    /// The actual property name that enters the checked factory from this field.
    pub(super) factory_entrance: Option<u32>,
}

pub(super) fn field_roots(
    classes: &[&Class<'_>],
    holders: &HashMap<SymbolId, Holder>,
    constructions: &[Construction],
    checked: &CheckedSource,
) -> Roots {
    let mut by_class: HashMap<SymbolId, HashSet<SpanKey>> = HashMap::new();
    for site in constructions {
        by_class
            .entry(site.class)
            .or_default()
            .insert(span_key(site.new));
    }
    let declarations: HashMap<_, _> = classes
        .iter()
        .filter_map(|class| {
            let id = class.id.as_ref()?;
            Some((id.symbol_id(), (id.span.start, *class)))
        })
        .collect();
    let bases: HashSet<_> = checked
        .object_facts
        .class_bases
        .values()
        .map(|base| base.0)
        .collect();
    let mut roots = Roots::new();
    for (symbol, sites) in by_class {
        let Some(&(_, class)) = declarations.get(&symbol) else {
            continue;
        };
        let Some(holder) = holders.get(&symbol) else {
            continue;
        };
        let Some(constructor) = class.body.body.iter().find_map(|member| match member {
            ClassElement::MethodDefinition(method)
                if method.span.start == holder.constructor_start =>
            {
                Some(method)
            }
            _ => None,
        }) else {
            continue;
        };
        let Some(before_owner) =
            owner_readiness(class, constructor, holder, holders, &declarations, checked)
        else {
            continue;
        };
        let Some(&(start, owner)) = declarations.get(&holder.behaviour) else {
            continue;
        };
        let shape = ShapeId(start);
        // A derived behaviour needs the inherited declaration-to-slot mapping, which is
        // not supplied by the direct field identity below.
        if bases.contains(&start) {
            continue;
        }
        let mut fields = HashMap::new();
        let mut represented = HashSet::default();
        for member in &owner.body.body {
            let ClassElement::PropertyDefinition(field) = member else {
                continue;
            };
            if field.r#static || field.computed || !field.decorators.is_empty() {
                continue;
            }
            let PropertyKey::StaticIdentifier(key) = &field.key else {
                continue;
            };
            let Some(value) = field.value.as_ref().map(Expression::without_parentheses) else {
                continue;
            };
            let mut factory = None;
            let mut factory_entrance = None;
            match value {
                Expression::NewExpression(new) if sites.contains(&span_key(new.span)) => {
                    represented.insert(span_key(new.span));
                }
                Expression::CallExpression(call) => {
                    // Disambiguate the field's checked helper layout from other
                    // helper allocations in the factory; this is not a result proof.
                    if checked
                        .object_facts
                        .object_field_shapes
                        .get(&SourceOffset(key.span.start))
                        != Some(&ShapeId(holder.class_start))
                    {
                        continue;
                    }
                    let Some((method, entrance)) = selected_factory(owner, call, checked) else {
                        continue;
                    };
                    factory = Some(method);
                    factory_entrance = Some(entrance);
                }
                _ => continue,
            }
            fields.insert(
                FieldId(key.span.start),
                RootField {
                    receipt: EarlyOwnerField {
                        owner: shape,
                        helper: ShapeId(holder.class_start),
                        factory,
                    },
                    factory_entrance,
                },
            );
        }
        // Every actual construction belongs either to its original direct
        // field or an ordinary method of this owner. The shared before-event
        // graph, not a result-type or a return spelling, closes the latter's
        // actual incoming chain to the candidate field calls.
        let mut constructing_methods = HashSet::default();
        for element in &owner.body.body {
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            let Some((declaration, body)) = ordinary_method(method) else {
                continue;
            };
            for site in &sites {
                if body.start <= site.0 && site.1 <= body.end {
                    represented.insert(*site);
                    constructing_methods.insert(declaration);
                }
            }
        }
        if constructing_methods.is_empty() {
            fields.retain(|_, field| field.receipt.factory.is_none());
        }
        if !fields.is_empty() && represented == sites {
            roots.insert(
                holder.constructor_start,
                Root {
                    fields,
                    constructing_methods,
                    before_owner,
                },
            );
        }
    }
    roots
}

/// Only a checked instance member of the actual owning behaviour is a candidate
/// factory entry. Its complete references are checked by the existing before-event
/// graph; its returned allocation and effects are checked on the actual lowered
/// body, not inferred from a return spelling or the declared result type.
fn selected_factory(
    owner: &Class<'_>,
    call: &CallExpression<'_>,
    checked: &CheckedSource,
) -> Option<(FunctionId, u32)> {
    let (declaration, entrance) = checked_instance_entrance(call, checked)?;
    owner.body.body.iter().find_map(|element| {
        let ClassElement::MethodDefinition(method) = element else {
            return None;
        };
        let (actual, _) = ordinary_method(method)?;
        (actual == declaration).then_some((FunctionId(declaration), entrance))
    })
}

/// One actual checked member occurrence, shared by field entrances and direct
/// same-owner edges in the bound before-event graph.
pub(super) fn checked_instance_entrance(
    call: &CallExpression<'_>,
    checked: &CheckedSource,
) -> Option<(u32, u32)> {
    let Expression::StaticMemberExpression(member) = call.callee.without_parentheses() else {
        return None;
    };
    if call.optional || member.optional || !matches!(member.object, Expression::ThisExpression(_)) {
        return None;
    }
    let entrance = member.property.span.start;
    let [Bound::Code(declaration)] = checked
        .erased
        .bindings
        .get(&SourceOffset(entrance))?
        .as_slice()
    else {
        return None;
    };
    Some((declaration.0, entrance))
}

fn ordinary_method(method: &MethodDefinition<'_>) -> Option<(u32, Span)> {
    let PropertyKey::StaticIdentifier(key) = &method.key else {
        return None;
    };
    (method.kind == MethodDefinitionKind::Method
        && !method.r#static
        && !method.computed
        && method.decorators.is_empty())
    .then_some(())?;
    Some((key.span.start, method.value.body.as_ref()?.span))
}

/// The actual source constructor entrance, in ECMAScript order. The same source
/// graph judges calls in the default parameters and before this body boundary
/// as runs before the owner is ready. No type or name can advance the boundary.
fn owner_readiness(
    class: &Class<'_>,
    constructor: &MethodDefinition<'_>,
    holder: &Holder,
    holders: &HashMap<SymbolId, Holder>,
    declarations: &HashMap<SymbolId, (u32, &Class<'_>)>,
    checked: &CheckedSource,
) -> Option<usize> {
    let body = constructor.value.body.as_ref()?;
    let after_super = if class.heritage.is_some() {
        let mut base = SourceOffset(holder.class_start);
        let mut seen = HashSet::default();
        loop {
            let &parent = checked.object_facts.class_bases.get(&base)?;
            if !seen.insert(parent) {
                return None;
            }
            let (&symbol, &(_, declaration)) = declarations
                .iter()
                .find(|(_, (start, _))| *start == parent.0)?;
            // A base owner has its own installation boundary, not this one.
            if holders.contains_key(&symbol) {
                return None;
            }
            if declaration.heritage.is_none() {
                break;
            }
            base = parent;
        }
        let count = crate::tsnormalize::class_initializers::after_super(body);
        if count == 0 {
            return None;
        }
        count
    } else {
        0
    };
    if let Some(assigned) = &holder.declaration {
        let at = body
            .statements
            .iter()
            .position(|stmt| stmt.span() == assigned.statement)?;
        (at >= after_super).then_some(at)
    } else {
        Some(after_super)
    }
}
