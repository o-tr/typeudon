//! Owner-bound allocation transport uses the ordinary class-view member and
//! Behaviour export ABI. No helper class or member is printed into source.
use super::*;
use anyhow::Context;
use check::owner_references::{Contract, Role};

/// A reserved transport segment shares the existing generated segment naming
/// and ABI wrapper protocol, but cannot be written by any source interface.
fn segment(contract: &Contract) -> TypeIdPrefix {
    TypeIdPrefix {
        kind: TypeIdKind::Interface,
        identity: contract.segment_identity(),
        name: "allocation".into(),
        bases: Vec::new(),
    }
}

fn layout(
    prefix: &TypeIdPrefix,
    member: &h::BehaviourMemberOrigin,
    count: usize,
    result: h::ReturnKind,
) -> check::BehaviourLayout {
    let names = std::iter::once("receiver".to_owned())
        .chain((0..count).map(|index| format!("argument{index}")))
        .collect::<Vec<_>>();
    let (label, parameters, result) = catalog::interface_names(
        &prefix.qualified_identity(),
        &Contract::method_identity(member),
        &names,
        !matches!(result, h::ReturnKind::Void),
    );
    check::BehaviourLayout {
        label,
        parameters,
        result,
    }
}

fn signature(
    view: h::ViewId,
    arguments: &[h::ValueType],
    result: h::ReturnKind,
) -> check::MethodSignature {
    check::MethodSignature {
        parameters: std::iter::once(h::ValueType::view(view))
            .chain(arguments.iter().copied())
            .map(|ty| check::ParameterSignature {
                ty,
                stable_reference: false,
                never: false,
            })
            .collect(),
        return_kind: result.into(),
        never: false,
    }
}

struct MemberDispatch<'a> {
    view: h::ViewId,
    contract: &'a Contract,
    binding: h::OwnerReferenceMethodBinding,
    signature: check::MethodSignature,
    layout: check::BehaviourLayout,
    result: h::ReturnKind,
    view_function: h::FunctionId,
}

impl Builder<'_> {
    /// Populate the already checked class view with either its actual local
    /// dispatch exports or the one transport implementation that talks to the
    /// allocation's owner. The latter never reads a local source property.
    pub(in crate::frontend) fn install_owner_reference_dispatch(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
    ) -> Result<Vec<catalog::ExportedMethod>> {
        let mut exports = Vec::new();
        let mut contracts: Vec<_> = self
            .checked
            .object_facts
            .owner_reference_views
            .iter()
            .map(|(&view, contract)| (view, contract.clone()))
            .collect();
        contracts.sort_by_key(|(view, _)| view.0);
        for (view, contract) in contracts {
            let metadata = self
                .checked
                .view_facts
                .class_views
                .get(&view)
                .context("owner reference lacks ordinary class view")?
                .clone();
            let implementation = self
                .checked
                .view_facts
                .views
                .get(&view)
                .context("owner reference lacks checked members")?
                .clone();
            let prefix = segment(&contract);
            let mut targets = HashMap::default();
            for member in metadata.members {
                // The source contract has already selected the ordinary member.
                // Lowering reads its checked signature, not another eligibility rule.
                let Some(h::ViewMember::Method {
                    parameters,
                    result,
                    function,
                    ..
                }) = implementation.members.get(&member.id)
                else {
                    anyhow::bail!("admitted owner-reference member lacks checked method");
                };
                let original = member.original.context(
                    "admitted owner-reference member lacks checked original declaration",
                )?;
                let request = MemberDispatch {
                    view,
                    contract: &contract,
                    binding: h::OwnerReferenceMethodBinding {
                        held: contract.original.clone(),
                        member: original.clone(),
                    },
                    signature: signature(view, parameters, *result),
                    layout: layout(&prefix, &original, parameters.len(), *result),
                    result: *result,
                    view_function: *function,
                };
                let function = self.owner_reference_dispatch_function(&request, &prefix)?;
                let id = function.id;
                match contract.role {
                    Role::Owner(_) => {
                        exports.push(catalog::ExportedMethod::owner_reference_export(
                            request.binding,
                            prefix.qualified_identity(),
                            request.layout,
                            &function,
                        ))
                    }
                    Role::Remote => {
                        targets.insert(member.id, h::ViewTarget::Method(id));
                    }
                }
                ensure!(
                    functions.insert(id, function).is_none(),
                    "owner reference dispatch identity overlaps"
                );
            }
            if matches!(contract.role, Role::Remote) {
                self.owner_reference_targets.insert(view, targets);
            }
        }
        Ok(exports)
    }

    fn owner_reference_dispatch_function(
        &mut self,
        member: &MemberDispatch<'_>,
        prefix: &TypeIdPrefix,
    ) -> Result<h::Function> {
        let checked_result = match member.result {
            h::ReturnKind::Void => CheckedCallResult::Void,
            h::ReturnKind::Value(ty) => CheckedCallResult::Value(
                ty,
                record_arguments::result_layout(&self.checked.object_facts, ty).ok_or_else(
                    || {
                        typeudon_hir::Unsupported::reject(
                            "owner-bound member result lacks a carried layout",
                        )
                    },
                )?,
            ),
        };
        typeudon_hir::ensure_supported!(
            member
                .signature
                .parameters
                .iter()
                .all(|parameter| record_arguments::layout(
                    &self.checked.object_facts,
                    parameter.ty
                )
                .is_some()),
            "owner-bound member parameter lacks a carried layout"
        );
        let id = self.reserve_deferred_callable()?;
        let origin = h::Origin {
            start: id.0,
            end: id.0,
        };
        let remote = matches!(member.contract.role, Role::Remote);
        let generated = member
            .signature
            .parameters
            .iter()
            .skip(usize::from(remote))
            .enumerate()
            .map(|(index, parameter)| {
                self.binding(&format!("argument{index}"), parameter.ty, false)
            })
            .collect::<Vec<_>>();
        let mut arguments = generated
            .iter()
            .map(|binding| self.expr_of(origin, h::ExprKind::Local(binding.id)))
            .collect::<Vec<_>>();
        let target = if remote {
            let identity = prefix.qualified_identity();
            let method = Contract::method_identity(&member.binding.member);
            let pair = check::owner_reference_transport();
            let Some(h::PayloadKind::Native(kind)) = pair.owner_type().payload else {
                unreachable!()
            };
            let transport = TransportIdentity {
                class: &identity,
                method: &method,
                receiver: pair.owner_type(),
                nominal: None,
                owner_reference: Some(&member.binding),
            };
            let helper = self.behaviour_call_function(
                transport,
                prefix,
                &member.layout,
                &member.signature,
                &checked_result,
                (false, &[], false),
            )?;
            // The owner comes first in the call, before the view that the signature starts with.
            let copied: Vec<_> = abi::parameter_storage(
                |ty| record_arguments::layout(&self.checked.object_facts, ty),
                member.signature.parameters.iter().map(|p| p.ty),
                record_arguments::StorageEffect::Copy,
            )
            .map(|(index, _)| index + 1)
            .collect();
            if !copied.is_empty() {
                // Every argument is a parameter of this function, so whether it is handed over
                // depends on who calls it, which the analysis of the finished program answers.
                let owner = self.behaviour_call_function(
                    transport,
                    prefix,
                    &member.layout,
                    &member.signature,
                    &checked_result,
                    (true, &[], false),
                )?;
                self.handover_candidates.push(h::HandoverCandidate {
                    origin,
                    copy: helper,
                    owner,
                    positions: copied,
                });
            }
            self.sync_peer_calls = true;
            let this = self.expr_of(origin, h::ExprKind::This);
            let owner = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::OwnerReferenceReadOwner {
                        view: member.view,
                        kind,
                    }),
                    receiver: None,
                    arguments: vec![this],
                },
            );
            let this = self.expr_of(origin, h::ExprKind::This);
            let view = self.expr_of(
                origin,
                h::ExprKind::ViewUpcast {
                    value: Box::new(this),
                    view: member.view,
                    narrowing: false,
                },
            );
            arguments.splice(0..0, [owner, view]);
            helper
        } else {
            member.view_function
        };
        let invoke = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function: target,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            },
        );
        let statements = vec![self.statement_of(
            origin,
            match member.result {
                h::ReturnKind::Void => h::StmtKind::Eval(invoke),
                h::ReturnKind::Value(_) => h::StmtKind::Return(Some(invoke)),
            },
        )];
        Ok(h::Function {
            id,
            is_async: false,
            kind: if remote {
                h::CallableKind::ObjectMethod
            } else {
                h::CallableKind::FreeFunction
            },
            parameters: generated
                .into_iter()
                .map(|binding| h::Parameter {
                    binding: binding.id,
                    name: binding.name,
                    ty: binding.declared,
                    initialization: h::ParameterInit::Required,
                    stable_reference: false,
                })
                .collect(),
            return_kind: member.result,
            body: h::Block {
                bindings: Vec::new(),
                statements,
            },
            object_shape: remote.then_some(member.contract.base),
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        })
    }
}
