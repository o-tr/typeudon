//! Materialize a checked implicit held invocation as an ordinary checked call.
//! A two-operand conversion receives both operands in their evaluation order;
//! the member read and invocation happen inside the function, not before the
//! other operand's effects. Rechecking these calls uses the same actual
//! callable storage and receiver authorities as an authored invocation.
use super::*;
use crate::check::registration::SymbolAt;
use crate::check::type_projection::RootTypeHome;
use std::ops::Range;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Order {
    Single,
    Left,
    Right,
}

#[derive(PartialEq, Eq)]
pub(in crate::check) struct HeldCall {
    owner: RootTypeHome,
    span: Range<usize>,
    comma: Option<Range<usize>>,
    callee: Option<Range<usize>>,
    order: Order,
}

impl HeldCall {
    pub(in crate::check) fn new(
        source: &str,
        owner: RootTypeHome,
        operand: P<Node>,
        operation: Option<P<Node>>,
    ) -> Option<Self> {
        let span = |node: P<Node>| {
            let start = tsrs_scanner::skip_trivia(source, node.global_pos()?) as usize;
            let end = node.global_end()? as usize;
            source.get(start..end)?;
            (start < end).then_some(start..end)
        };
        if let Some(call) = operation.filter(|node| node.kind() == Kind::CallExpression) {
            if super::super::registration::in_optional_chain(call)
                || call.as_call_expression().type_arguments().is_some()
            {
                return None;
            }
            let callee = call.as_call_expression().expression();
            return Some(Self {
                owner,
                span: span(call)?,
                comma: None,
                callee: Some(span(callee)?),
                order: Order::Single,
            });
        }
        if let Some(binary) = operation {
            let binary = binary.as_binary_expression();
            let (left, right) = (binary.left(), binary.right());
            let order = if left == operand {
                Order::Left
            } else if right == operand {
                Order::Right
            } else {
                return None;
            };
            let (left, right) = (span(left)?, span(right)?);
            if left.end >= right.start {
                return None;
            }
            return Some(Self {
                owner,
                span: left.start..right.end,
                comma: Some(left.end..right.start),
                callee: None,
                order,
            });
        }
        Some(Self {
            owner,
            span: span(operand)?,
            comma: None,
            callee: None,
            order: Order::Single,
        })
    }
}

fn declaration(name: &str, owner: &RootTypeHome, order: Order) -> String {
    let ty = owner.name();
    let (parameters, body) = match order {
        Order::Single => (format!("left: {ty}"), format!("left.{TO_STRING}()")),
        Order::Left => (
            format!("left: {ty}, right: string"),
            format!("left.{TO_STRING}() + right"),
        ),
        Order::Right => (
            format!("left: string, right: {ty}"),
            format!("left + right.{TO_STRING}()"),
        ),
    };
    format!("\nfunction {name}({parameters}): string {{ return {body}; }}\n")
}

/// The role census has already proved which concrete method declarations
/// may be writable slots. The generated source only needs the exact lexical
/// class type home; its ordinary invocation is then rechecked for the
/// actual carrier, not granted any unchecked layout or tag receipt.
pub fn plan_held_calls(
    checker: &mut Checker,
    host: &crate::check::host_registry::HostRegistry,
    input: &crate::check::source::SourceInventory<'_>,
) -> Option<SeparateCalls> {
    let mut types = HashMap::default();
    for slot in crate::check::method_fields::assigned_slots() {
        if slot.name().is_none_or(|name| name.text() != TO_STRING) {
            continue;
        }
        let Some(class) = slot.parent() else {
            continue;
        };
        if !input.source_set().contains(&class) {
            continue;
        }
        let Some(name) = class.name() else {
            continue;
        };
        let Some(symbol) = checker.symbol_at(name) else {
            continue;
        };
        let ty = checker.get_declared_type_of_symbol_exported(symbol);
        if crate::check::lexical_type_homes::source_root_class(checker, ty, |node| node == class)
            != Some(class)
            || held_string_method(
                checker,
                &host.library.object_conversion,
                ty,
                false,
                |owner| owner == Some(class),
            ) != Some(slot)
        {
            continue;
        }
        let Some(owner) = RootTypeHome::authored(input.text, name) else {
            continue;
        };
        let default_hint = host
            .library
            .object_conversion
            .allows_to_string(checker, ty, true);
        types.insert(ty, (owner, default_hint));
    }
    if types.is_empty() {
        return None;
    }
    let mut calls = Vec::new();
    for &node in &input.registered_nodes {
        for text in text_operands(checker, host, node) {
            let Some(hint) = text.object_hint else {
                continue;
            };
            let ty = crate::check::element_types::type_at(checker, text.operand);
            let Some((owner, default_hint)) = types.get(&ty) else {
                continue;
            };
            if hint && !default_hint {
                continue;
            }
            if let Some(call) =
                HeldCall::new(input.text, owner.clone(), text.operand, text.operation)
            {
                calls.push(call);
            }
        }
    }
    rewrite_held_calls(input, calls)
}

fn rewrite_held_calls(
    input: &crate::check::source::SourceInventory<'_>,
    mut calls: Vec<HeldCall>,
) -> Option<SeparateCalls> {
    if calls.is_empty() || calls.len() > crate::site::MAX_INSTANCES as usize {
        return None;
    }
    // An outer opening at the same byte precedes the inner one; a closing
    // is emitted in the reverse order. The only replacements are operator
    // gaps, so nested expressions and their own exact sites are retained.
    calls.sort_by_key(|call| (call.span.start, std::cmp::Reverse(call.span.end)));
    calls.dedup();
    let mut names: HashSet<_> = input
        .written_nodes
        .iter()
        .filter(|node| node.kind() == Kind::Identifier)
        .map(|node| node.text().to_owned())
        .collect();
    let mut helpers = HashMap::default();
    let mut edits = crate::edit_set::EditSet::new();
    let mut declarations = Vec::new();
    for call in &calls {
        let key = (call.owner.clone(), call.order);
        let name = match helpers.get(&key) {
            Some(name) => name,
            None => {
                let mut name = format!("__tu_held_text_{}", helpers.len());
                while !names.insert(name.clone()) {
                    name.push('_');
                }
                declarations.push(declaration(&name, &call.owner, call.order));
                helpers.entry(key).or_insert(name)
            }
        };
        if let Some(callee) = &call.callee {
            edits.replace(callee.clone(), name.clone());
        } else {
            edits.insert(call.span.start, format!("{name}("));
        }
        if let Some(comma) = &call.comma {
            edits.replace(comma.clone(), ", ");
        }
    }
    for call in calls.iter().rev() {
        if call.callee.is_none() {
            edits.insert(call.span.end, ")");
        }
    }
    for declaration in declarations {
        edits.insert(input.text.len(), declaration);
    }
    let text = edits.apply(input.text).ok()?;
    (text.len() < crate::site::MAX_INSTANCE_TEXT).then_some(SeparateCalls {
        text,
        copies: calls.len() as u32,
        bound_factories: Vec::new(),
        mixed_iterable_carriers: Vec::new(),
    })
}
