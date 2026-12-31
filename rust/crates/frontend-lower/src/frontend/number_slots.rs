//! Directional evidence for a checked, synchronous Number call and one actual
//! provider. This does not establish scene wiring or the runtime value of a Get.
use super::{
    abi, assembly,
    calls::behaviour::{GET_VARIABLE, SEND_EVENT, SET_VARIABLE, receiver_access},
};
use crate::{check, hir as h};

fn number() -> h::ValueType {
    h::ValueType::plain(h::ScalarKind::Number)
}

fn fragment<'a>(
    label: &str,
    inputs: impl Iterator<Item = &'a str>,
    result: Option<&str>,
) -> String {
    abi::fragment(
        label,
        inputs.map(|name| (name, (assembly::kind_name(number()), false))),
        result.map(|name| (name, assembly::kind_name(number()))),
    )
}

pub(super) fn number_inputs(signature: &check::MethodSignature) -> bool {
    !signature.never
        && signature
            .parameters
            .iter()
            .all(|p| !p.never && p.ty == number())
}

pub(super) fn checked_fragment(
    call: &check::BehaviourCall,
    prefixes: &[(String, crate::TypeIdPrefix)],
) -> Option<(h::BehaviourSelection, String)> {
    let signature = call.signature.as_ref()?;
    let layout = call.layout.as_ref()?;
    if call.rest
        || !number_inputs(signature)
        || signature.parameters.len() != layout.parameters.len()
    {
        return None;
    }
    if let Some(binding) = &call.nominal {
        if signature.return_kind != check::ReturnKind::Value(number()) {
            return None;
        }
        return Some((
            h::BehaviourSelection::Class(binding.clone()),
            fragment(
                &abi::typed_label(&layout.label),
                layout.parameters.iter().map(String::as_str),
                Some(layout.result.as_deref()?),
            ),
        ));
    }
    let (_, prefix) = prefixes.iter().find(|(class, _)| *class == call.class)?;
    if prefix.kind != crate::TypeIdKind::Interface
        || signature.return_kind != check::ReturnKind::Void
        || layout.result.is_some()
    {
        return None;
    }
    let layout = super::calls::behaviour::exported_layout(prefix, &call.method, layout);
    Some((
        h::BehaviourSelection::Interface {
            prefix: prefix.text(),
            member: call.method.clone(),
        },
        fragment(
            &layout.label,
            layout.parameters.iter().map(String::as_str),
            None,
        ),
    ))
}

/// A complete path from an actual caller operation to the field of the selected wrapper.
/// Only required Number slots have this representation. The result clear is not an input.
pub struct Receipt<'p> {
    caller: &'p h::Program,
    provider: &'p h::Program,
    site: &'p h::Expr,
    method: &'p h::BehaviourMethodAbi,
    inputs: Vec<(&'p h::Expr, &'p h::Field)>,
    result: Option<(&'p h::Expr, &'p h::Field)>,
}

#[derive(Clone, Copy)]
pub enum Direction {
    Input(usize),
    Result,
}

impl<'p> Receipt<'p> {
    pub fn method(&self) -> &'p h::BehaviourMethodAbi {
        self.method
    }

    /// A copied expression, even one with identical ids and origin, has no authority.
    pub fn field(
        &self,
        caller: &h::Program,
        site: &h::Expr,
        operation: &h::Expr,
        provider: &h::Program,
        direction: Direction,
    ) -> Option<&'p h::Field> {
        let (actual, field) = match direction {
            Direction::Input(i) => *self.inputs.get(i)?,
            Direction::Result => self.result?,
        };
        (std::ptr::eq(self.caller, caller)
            && std::ptr::eq(self.provider, provider)
            && std::ptr::eq(self.site, site)
            && std::ptr::eq(actual, operation))
        .then_some(field)
    }
}

fn evaluated(stmt: &h::Stmt) -> Option<&h::Expr> {
    let h::StmtKind::Eval(expr) = &stmt.kind else {
        return None;
    };
    Some(expr)
}

fn operation<'p>(
    expr: &'p h::Expr,
    receiver: h::BindingId,
    signature: &str,
    types: Vec<h::ValueType>,
    result: Option<h::ValueType>,
) -> Option<(&'p str, &'p [h::Expr])> {
    let h::ExprKind::Call {
        target: h::CallTarget::Host(h::HostCall::Native(h::NativeMember::External(member))),
        receiver: Some(target),
        arguments,
    } = &expr.kind
    else {
        return None;
    };
    let [name, rest @ ..] = arguments.as_slice() else {
        return None;
    };
    let h::ExprKind::Literal(h::Literal::String(name)) = &name.kind else {
        return None;
    };
    (matches!(target.kind, h::ExprKind::Local(id) if id == receiver)
        && !member.is_static
        && member.receiver == check::behaviour_handle_type()
        && arguments.len() == types.len()
        && member.access == receiver_access(signature, types, result, arguments.len()))
    .then_some((name, rest))
}

fn field(program: &h::Program, id: h::FieldId) -> Option<&h::Field> {
    let mut fields = program.fields.iter().filter(|f| f.identity == id);
    let field = fields.next()?;
    let name = field.serialized_name.as_deref()?;
    (fields.next().is_none()
        && field.ty == number()
        && program
            .fields
            .iter()
            .filter(|other| other.serialized_name.as_deref() == Some(name))
            .count()
            == 1)
        .then_some(field)
}

/// The checker anchors a specific helper call. Follow the selected typed event to its
/// actual wrapper body and compare both ends with the published ABI fragment.
pub fn bind<'p>(
    index: &h::flow::Index<'p>,
    site: &'p h::Expr,
    provider: &'p h::Program,
) -> Option<Receipt<'p>> {
    if !std::ptr::eq(index.behaviour_site(site.id)?, site) {
        return None;
    }
    let caller = index.program();
    let h::ExprKind::Call {
        target: h::CallTarget::Project { function, .. },
        arguments,
        ..
    } = &site.kind
    else {
        return None;
    };
    let call = caller.behaviour_call_abis.get(function)?;
    let helper = caller.functions.get(function)?;
    let exports = provider.behaviour_export_abi.as_ref()?;
    let (method, interface) = match caller.checked_direct_calls.behaviour_selection(site.id)? {
        h::BehaviourSelection::Class(_) => (call.nominal_method(exports).ok()?, false),
        h::BehaviourSelection::Interface { member, .. } => {
            (call.interface_method(exports, member)?, true)
        }
    };
    let target = method.nominal.as_ref()?.target;
    let handler = provider.functions.get(&target)?;
    let mut entries = provider
        .entries
        .iter()
        .filter(|e| e.label.name() == method.label);
    let entry = entries.next()?;
    let transport = match (&entry.label, interface) {
        (h::EntryLabel::TypedExport { transport, .. }, false)
            if *transport == abi::typed_label(&method.label) =>
        {
            transport
        }
        (
            h::EntryLabel::Transport {
                name,
                async_peer: false,
            },
            true,
        ) => name,
        _ => return None,
    };
    let wrapper = provider.functions.get(&entry.method)?;
    if entries.next().is_some()
        || helper.id != *function
        || handler.id != target
        || wrapper.id != entry.method
        || !caller.behaviour_call_helpers.contains(function)
        || helper.parameters.len() != arguments.len()
        || helper.is_async
        || handler.is_async
        || wrapper.is_async
        || handler.return_kind
            != if interface {
                h::ReturnKind::Void
            } else {
                h::ReturnKind::Value(number())
            }
        || helper.return_kind != handler.return_kind
    {
        return None;
    }
    let [stmt] = wrapper.body.statements.as_slice() else {
        return None;
    };
    let expr = evaluated(stmt)?;
    let (value, output) = if interface {
        (expr, None)
    } else {
        let publication = expr.write()?;
        let h::Place::Field {
            target: h::FieldTarget::Behavior(output),
            receiver: None,
        } = publication.target
        else {
            return None;
        };
        (publication.stored?, Some(field(provider, *output)?))
    };
    let h::ExprKind::Call {
        target:
            h::CallTarget::Project {
                function: selected,
                kind: h::CallableKind::InstanceMethod,
                shape: None,
            },
        receiver: None,
        arguments: delivered,
    } = &value.kind
    else {
        return None;
    };
    let (receiver, params) = helper.parameters.split_first()?;
    if *selected != target
        || params.len() != delivered.len()
        || params.len() != handler.parameters.len()
        || params
            .iter()
            .any(|p| p.ty != number() || !matches!(p.initialization, h::ParameterInit::Required))
        || handler.parameters.iter().any(|p| {
            p.ty != number()
                || match p.initialization {
                    h::ParameterInit::Required => false,
                    h::ParameterInit::Default(_) => !interface,
                    h::ParameterInit::Optional => true,
                }
        })
    {
        return None;
    }
    let string = h::ValueType::plain(h::ScalarKind::String);
    let write = |stmt| {
        operation(
            stmt,
            receiver.binding,
            SET_VARIABLE,
            vec![string, number()],
            None,
        )
    };
    let (writes, tail) = helper.body.statements.split_at_checked(params.len())?;
    let (send, propagate, result) = match (tail, output) {
        ([send, propagate], None) => (send, propagate, None),
        ([clear, send, propagate, returned], Some(output)) => {
            let h::StmtKind::Return(Some(read)) = &returned.kind else {
                return None;
            };
            let (result, _) = operation(
                read,
                receiver.binding,
                GET_VARIABLE,
                vec![string],
                Some(number()),
            )?;
            let (cleared, [zero]) = write(evaluated(clear)?)? else {
                return None;
            };
            if result != cleared
                || output.serialized_name.as_deref()? != result
                || !matches!(zero.kind, h::ExprKind::Literal(h::Literal::Number(0.0)))
            {
                return None;
            }
            (send, propagate, Some((read, output)))
        }
        _ => return None,
    };
    let (event, _) = operation(
        evaluated(send)?,
        receiver.binding,
        SEND_EVENT,
        vec![string],
        None,
    )?;
    let h::ExprKind::Call {
        target: h::CallTarget::Host(h::HostCall::PropagateCompletion),
        receiver: Some(peer),
        arguments: completion,
    } = &evaluated(propagate)?.kind
    else {
        return None;
    };
    if event != transport
        || !completion.is_empty()
        || !matches!(peer.kind,h::ExprKind::Local(id) if id==receiver.binding)
    {
        return None;
    }
    let mut inputs = Vec::new();
    for ((stmt, param), arg) in writes.iter().zip(params).zip(delivered) {
        let op = evaluated(stmt)?;
        let (name, [source]) = write(op)? else {
            return None;
        };
        let h::ExprKind::Get {
            target: h::FieldTarget::Behavior(id),
            receiver: None,
        } = arg.kind
        else {
            return None;
        };
        let input = field(provider, id)?;
        if !matches!(source.kind,h::ExprKind::Local(id) if id == param.binding)
            || input.serialized_name.as_deref()? != name
        {
            return None;
        }
        inputs.push((op, input));
    }
    let names = inputs
        .iter()
        .filter_map(|(_, field)| field.serialized_name.as_deref());
    (fragment(
        event,
        names,
        result.and_then(|(_, f)| f.serialized_name.as_deref()),
    ) == method.signature)
        .then_some(Receipt {
            caller,
            provider,
            site,
            method,
            inputs,
            result,
        })
}
