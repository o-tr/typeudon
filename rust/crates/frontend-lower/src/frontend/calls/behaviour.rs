//! A call to a method of another behaviour.
//!
//! The call is one function per class and method, synthesized here: it checks the callee's type
//! id, raises the event, and raises the callee's exception, whatever it threw, in the caller. The caller passes
//! the reference it holds as the argument, so the check and the call stay one unit. Nothing
//! suspends inside it: `async_budget_safety::validate` scans every function reachable from
//! a suspending one and treats a `HostCall::Native` as an effect that is not isolated, which the
//! extern calls here are, so a program that would slice this body is refused. Admitting native
//! calls to that scan is a change that needs an atomic region first.
use super::*;
mod external;
mod external_field;
mod owner_reference;
use crate::hir::{ExternalAccess, ExternalMember, ExternalType, NativeKind, NativeMember};
use crate::{TypeIdKind, TypeIdPrefix};
use record_arguments::{Layout, ResultLayout};
use std::borrow::Cow;

const EVENT_RECEIVER: &str = "VRCUdonCommonInterfacesIUdonEventReceiver";
pub(in crate::frontend) const GET_VARIABLE: &str =
    "__GetProgramVariable__SystemString__SystemObject";
pub(in crate::frontend) const SEND_EVENT: &str = "__SendCustomEvent__SystemString__SystemVoid";
pub(in crate::frontend) const SET_VARIABLE: &str =
    "__SetProgramVariable__SystemString_SystemObject__SystemVoid";
pub(in crate::frontend) fn receiver_access(
    signature: &str,
    arguments: Vec<h::ValueType>,
    result: Option<h::ValueType>,
    arity: usize,
) -> ExternalAccess {
    ExternalAccess::Method {
        signature: format!("{EVENT_RECEIVER}.{signature}"),
        arguments,
        result,
        type_argument: None,
        component_result: false,
        result_by_reference: None,
        enums: vec![None; arity],
        optional_enums: 0,
    }
}
const TYPE_ID: &str = h::TYPE_ID_VARIABLE;

/// What a refused parameter is, so the call site can be fixed. An aggregate is not copied into the
/// variable of another behaviour, which would give the callee a snapshot where the caller expects
/// to share one, so it is named rather than carried.
fn carrier_kind(ty: h::ValueType) -> &'static str {
    match ty.payload {
        Some(
            h::PayloadKind::Array(_)
            | h::PayloadKind::TypedArray(_)
            | h::PayloadKind::NativeArray(_)
            | h::PayloadKind::ExternalArray(..),
        ) => "an array",
        Some(h::PayloadKind::Object(_) | h::PayloadKind::View(_)) => "an object",
        Some(h::PayloadKind::Map(_)) => "a map",
        _ if ty.undefined => "a value that may be undefined",
        Some(h::PayloadKind::Scalar(_)) if ty.nullable() => {
            "a nullable scalar of a kind with no presence flag"
        }
        _ => "a value of a type with no exported variable",
    }
}

pub struct BehaviourCallFunction {
    pub function: h::Function,
}

pub(in crate::frontend) type WriteRecordSlot<'a, 'source> =
    dyn FnMut(&mut Builder<'source>, &str, h::ValueType, h::Expr) -> Result<h::Stmt> + 'a;

struct ArgumentWrites {
    statements: Vec<h::Stmt>,
    arrays: Vec<h::Declaration>,
    owner_arguments: Vec<h::OwnerReferenceArgument>,
}

#[derive(Clone, Copy)]
struct TransportIdentity<'a> {
    class: &'a str,
    method: &'a str,
    receiver: h::ValueType,
    nominal: Option<&'a h::BehaviourCallBinding>,
    owner_reference: Option<&'a h::OwnerReferenceMethodBinding>,
}

enum CheckedCallResult {
    Void,
    Value(h::ValueType, ResultLayout),
    Async(Option<h::ValueType>),
}

impl CheckedCallResult {
    fn value_type(&self) -> Option<h::ValueType> {
        match self {
            Self::Void => None,
            Self::Value(ty, _) => Some(*ty),
            Self::Async(ty) => *ty,
        }
    }
}

/// The names a call through `prefix` uses: an interface's wrappers have names of their own.
pub(in crate::frontend) fn exported_layout<'a>(
    prefix: &TypeIdPrefix,
    method: &str,
    layout: &'a check::BehaviourLayout,
) -> Cow<'a, check::BehaviourLayout> {
    if prefix.kind != TypeIdKind::Interface {
        return Cow::Borrowed(layout);
    }
    let (label, parameters, result) = catalog::interface_names(
        &prefix.qualified_identity(),
        method,
        &layout.parameters,
        layout.result.is_some(),
    );
    Cow::Owned(check::BehaviourLayout {
        label,
        parameters,
        result,
    })
}

impl<'source> Builder<'source> {
    /// `ref.method()` as a call of the function that runs it on the other behaviour.
    pub(in crate::frontend) fn behaviour_call(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        fact: &check::BehaviourCall,
        chain: bool,
        awaited: bool,
    ) -> Result<h::ExprKind> {
        if let Some(reason) = fact.refusal {
            typeudon_hir::bail_unsupported!("{} cannot be called: {reason}", fact.method);
        }
        // The awaited path in `expressions.rs` calls this without going through `call`, which
        // refuses an optional call first, so `call.optional` is tested here as well.
        typeudon_hir::ensure_supported!(
            !chain && !call.optional && !member.optional,
            "an optional call of another behaviour is unsupported"
        );
        let Some((_, prefix)) = self
            .type_id_prefixes
            .iter()
            .find(|(class, _)| class.as_str() == fact.class)
        else {
            typeudon_hir::bail_unsupported!(
                "{} is declared in a project without a package name, so a call cannot check that the behaviour it reaches is a {}",
                fact.class,
                fact.class
            );
        };
        let prefix = prefix.clone();
        // Why not where a value is required: a `for` update is dropped but held as one value.
        let dropped =
            !self.value_required && self.discarded_call == Some((call.span.start, call.span.end));
        let (Some(layout), Some(signature)) = (&fact.layout, &fact.signature) else {
            typeudon_hir::bail_unsupported!(
                "{} cannot be called: the exported layout of the method cannot be derived",
                fact.method
            );
        };
        if prefix.kind == TypeIdKind::HandWritten {
            return self.external_behaviour_call(call, member, fact, layout, signature, dropped);
        }
        // An interface's prefix starts with `&` (the segment of the type id) and names the
        // interface as it was written; the checker left the member's own names for it to spell.
        let exported = exported_layout(&prefix, &fact.method, layout);
        let layout = exported.as_ref();
        let peer_layout;
        let async_peer = matches!(signature.return_kind, check::ReturnKind::Async(_));
        let layout = if async_peer {
            typeudon_hir::ensure_supported!(
                awaited
                    && prefix.kind != TypeIdKind::Interface
                    && !self.root_classes.iter().any(|class| class == fact.class)
                    && !fact.rest
                    && signature
                        .parameters
                        .iter()
                        .all(|p| matches!(p.ty.payload, None | Some(h::PayloadKind::Scalar(_)))),
                "{} cannot be called: an async method returns before its work is done; use await on a typed sub-behaviour with scalar parameters",
                fact.method
            );
            peer_layout = check::BehaviourLayout {
                label: format!("{}{}", h::ASYNC_PEER_PREFIX, layout.label),
                parameters: layout.parameters.clone(),
                result: if matches!(signature.return_kind, check::ReturnKind::Async(None)) {
                    None
                } else {
                    layout.result.clone()
                },
            };
            self.async_peer_calls = true;
            &peer_layout
        } else {
            self.sync_peer_calls = true;
            layout
        };
        let mut signature = signature.clone();
        let own_positions = self.substitute_own_handles(call, fact, &mut signature)?;
        let signature = &signature;
        let result = self.check_carried_signature(call, fact, layout, signature, dropped)?;
        // A result nobody reads is not read back: no variable of it is needed.
        let dropped = dropped && matches!(result, CheckedCallResult::Value(..));
        let receiver = self.expr(&member.object)?;
        // A synchronous remote prefix must only descend the ownership tree.
        // A handle or alias could point back to a program whose frames are live.
        if async_peer {
            typeudon_hir::ensure_supported!(
                self.current_shape.is_none()
                    && matches!(&receiver.kind,
                    h::ExprKind::Get { target: h::FieldTarget::Behavior(field), receiver: None }
                    if self.async_peer_fields.contains(field)),
                "await of another behaviour requires a direct @SubBehaviour field"
            );
        }
        let mut arguments = vec![receiver];
        let mut lowered = self.arguments_with_spreads(&call.arguments, None)?;
        for &index in &own_positions {
            let span = lowered[index].origin;
            lowered[index] = self.own_handle(span);
        }
        arguments.extend(lowered);
        // The receiver comes first here, which moves the position of each spread argument (counted
        // without it) and of the rest parameter by one.
        for spread in &mut self.spreads {
            spread.0 += 1;
        }
        // The arguments from the rest parameter's position on are the elements of its array: the
        // call packs them (`rest_parameters`), so only the parameters before it are filled in.
        let fixed = signature.parameters.len() - usize::from(fact.rest);
        // An argument the call leaves out is one the checker found optional, and the callee reads
        // `undefined` for it as it does for one that is given as `undefined`.
        while arguments.len() <= fixed {
            let span = h::Origin {
                start: call.span.end,
                end: call.span.end,
            };
            arguments.push(self.expr_of(span, h::ExprKind::Literal(h::Literal::Undefined)));
        }
        // A copied identity requires the whole-program handover proof even
        // for a literal: something else may still hold one of its children.
        let mut hands_over_possible = false;
        let mut pending = Vec::new();
        for (index, form) in abi::parameter_storage(
            |ty| record_arguments::layout(&self.checked.object_facts, ty),
            signature.parameters.iter().map(|p| p.ty),
            record_arguments::StorageEffect::Copy,
        ) {
            hands_over_possible = true;
            let position = index + 1;
            if index == fixed {
                // Packing creates a fresh rest array, but its rows may be aliased.
                if matches!(form, Layout::Array(catalog::CarriedArray::Jagged(_))) {
                    pending.push(position);
                }
            } else if !matches!(form, Layout::Record { nullable: true, .. })
                || !matches!(
                    arguments[position].kind,
                    h::ExprKind::Literal(h::Literal::Null)
                )
            {
                pending.push(position);
            }
        }
        let hands_over = hands_over_possible && pending.is_empty();
        let identity = TransportIdentity {
            class: fact.class,
            method: &fact.method,
            receiver: h::ValueType::native(NativeKind::External(ExternalType(
                self.checked.behaviour_class(fact.class),
            ))),
            nominal: fact.nominal.as_ref(),
            owner_reference: None,
        };
        let function = self.behaviour_call_function(
            identity,
            &prefix,
            layout,
            signature,
            &result,
            (hands_over, &own_positions, dropped),
        )?;
        if fact.rest
            && let Some(h::PayloadKind::Array(element)) =
                signature.parameters.last().and_then(|rest| rest.ty.payload)
        {
            self.rest_parameters.insert(function, (fixed + 1, element));
        }
        if hands_over_possible && !pending.is_empty() {
            let owner = self.behaviour_call_function(
                identity,
                &prefix,
                layout,
                signature,
                &result,
                (true, &own_positions, dropped),
            )?;
            if fact.rest
                && let Some(h::PayloadKind::Array(element)) =
                    signature.parameters.last().and_then(|rest| rest.ty.payload)
            {
                self.rest_parameters.insert(owner, (fixed + 1, element));
            }
            self.handover_candidates.push(h::HandoverCandidate {
                origin: h::Origin {
                    start: call.span.start,
                    end: call.span.end,
                },
                copy: function,
                owner,
                positions: pending,
            });
        }
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        })
    }

    /// A parameter that receives `this` travels as the program's own handle: the positions that do.
    fn substitute_own_handles(
        &mut self,
        call: &CallExpression<'_>,
        fact: &check::BehaviourCall,
        signature: &mut check::MethodSignature,
    ) -> Result<Vec<usize>> {
        // The only value of the compiled behaviour's own type is `this`, which travels as the
        // program's own handle. The callee sees the class as a handle (a type-only import), so
        // the parameter is carried as one here too; any other argument could not be that value.
        let own_handle = h::ValueType::native(NativeKind::External(check::behaviour_handle_type()));
        let mut own_positions = Vec::new();
        for (index, parameter) in signature.parameters.iter_mut().enumerate() {
            // Inside a helper object `this` is that object, whatever type an assertion gives it.
            if let Some(h::PayloadKind::Object(shape)) = parameter.ty.payload
                && self.current_shape.is_none()
                && fact.this_is_instance
                && !parameter.ty.nullable()
                && !parameter.ty.undefined
                && shape == self.behaviour_shape
            {
                typeudon_hir::ensure_supported!(
                    call.arguments.get(index).is_some_and(|argument| {
                        matches!(
                            argument
                                .as_expression()
                                .map(Expression::get_inner_expression),
                            Some(Expression::ThisExpression(_))
                        )
                    }),
                    "{} cannot be called: a parameter of the behaviour's own type receives only `this`",
                    fact.method
                );
                parameter.ty = own_handle;
                own_positions.push(index);
            }
        }
        // A nominal class or interface handle parameter receives the program's
        // own handle only with the appropriate checked exported identity.
        let handle_name = |parameter: &crate::check::ParameterSignature| match parameter.ty.payload
        {
            Some(h::PayloadKind::Native(NativeKind::External(external))) => external.0.behaviour,
            _ => None,
        };
        for (index, parameter) in signature.parameters.iter_mut().enumerate() {
            // A class-typed handle accepts the actual current instance only
            // when its original nominal ancestry exports that class prefix.
            // A structurally equal class is not enough.
            use typeudon_frontend_registration::{
                check::nominal_behaviours::Receiver,
                site::{Expr, Site},
            };
            if own_positions.contains(&index) {
                continue;
            }
            let prefix = handle_name(parameter).and_then(|name| {
                self.type_id_prefixes
                    .iter()
                    .find(|(class, _)| class.as_str() == name)
                    .map(|(_, prefix)| prefix)
            });
            let nominal = if self.current_shape.is_none()
                && let Some(argument) = call.arguments.get(index).and_then(|a| a.as_expression())
                && let Some(Receiver::Current {
                    nominal: Some(entry),
                    ..
                }) = self
                    .checked
                    .nominal_behaviours
                    .receivers
                    .get(&Site::<Expr>::of_oxc_expr(argument.get_inner_expression()))
                && let Some(target) = prefix.filter(|prefix| prefix.kind == TypeIdKind::Class)
            {
                typeudon_hir::ensure_supported!(
                    self.checked.nominal_behaviours.entry_as(entry, target),
                    "{} cannot be called: the current behaviour does not export the nominal class of its argument",
                    fact.method
                );
                true
            } else {
                false
            };
            let interface = if !nominal
                && self.current_shape.is_none()
                && fact.this_is_instance
                && fact
                    .interface_parameters
                    .get(index)
                    .copied()
                    .unwrap_or(false)
                && call.arguments.get(index).is_some_and(|argument| {
                    matches!(
                        argument
                            .as_expression()
                            .map(Expression::get_inner_expression),
                        Some(Expression::ThisExpression(_))
                    )
                }) {
                // An interface is exported only with an unambiguous declaration identity.
                let identity = prefix
                    .filter(|prefix| prefix.kind == TypeIdKind::Interface)
                    .map(TypeIdPrefix::qualified_identity);
                typeudon_hir::ensure_supported!(
                    identity.is_some_and(|identity| self
                        .own_interface_exports
                        .contains(identity.as_str())),
                    "{} cannot be called: `this` is passed for an interface its class does not list in `implements`, so no callback through it could be checked",
                    fact.method
                );
                true
            } else {
                false
            };
            if nominal || interface {
                // Keep the exact nullable/undefined domain of the callee's layout.
                let mut handle = own_handle;
                if parameter.ty.nullable() {
                    handle = handle.join(h::ValueType::NULL)?;
                }
                if parameter.ty.undefined {
                    handle = handle.join(h::ValueType::UNDEFINED)?;
                }
                parameter.ty = handle;
                own_positions.push(index);
            }
        }
        Ok(own_positions)
    }

    /// Selects the admitted result transport before lowering the call's receiver and arguments.
    fn check_carried_signature(
        &self,
        call: &CallExpression<'_>,
        fact: &check::BehaviourCall,
        layout: &check::BehaviourLayout,
        signature: &check::MethodSignature,
        dropped: bool,
    ) -> Result<CheckedCallResult> {
        for (index, parameter) in signature.parameters.iter().enumerate() {
            let form = record_arguments::layout(&self.checked.object_facts, parameter.ty);
            typeudon_hir::ensure_supported!(
                !(fact.rest && index + 1 == signature.parameters.len())
                    || matches!(form, Some(Layout::Array(_) | Layout::Reference(_))),
                "{} cannot be called: its rest parameter is {}, which has no element type that one variable can carry (a number, boolean, string, bigint or UdonInt)",
                fact.method,
                carrier_kind(parameter.ty)
            );
            typeudon_hir::ensure_supported!(
                form.is_some(),
                "{} cannot be called: parameter {} ({}) is not carried by one variable",
                fact.method,
                index + 1,
                carrier_kind(parameter.ty)
            );
        }
        let result = match signature.return_kind {
            check::ReturnKind::Void => CheckedCallResult::Void,
            check::ReturnKind::Value(ty) => {
                let Some(carrier) = record_arguments::result_layout(&self.checked.object_facts, ty)
                else {
                    typeudon_hir::bail_unsupported!(
                        "{} cannot be called: a result of this type is not carried by one variable",
                        fact.method
                    );
                };
                typeudon_hir::ensure_supported!(
                    dropped || !catalog::breaks_when_unwritten(ty),
                    "{} cannot be called: its result is a Unity object that the type says is never null, and a callee that did not run leaves none (declare it `T | null` and test it)",
                    fact.method
                );
                CheckedCallResult::Value(ty, carrier)
            }
            check::ReturnKind::Async(result) => {
                typeudon_hir::ensure_supported!(
                    result.is_none_or(|ty| matches!(
                        ty.payload,
                        None | Some(h::PayloadKind::Scalar(_))
                    )),
                    "an async sub-behaviour result must be scalar"
                );
                CheckedCallResult::Async(result)
            }
        };
        // Why last: a value that no variable carries has its own, more exact reason above. A
        // function value can be carried, as the number that names it in the program that made
        // it, which means something else in the other program.
        typeudon_hir::ensure_supported!(
            !fact.holds_functions,
            "{} cannot be called: {}",
            fact.method,
            check::BehaviourCall::FUNCTION_VALUE_REFUSAL
        );
        // The derivation and the signature are two views of one declaration; if they disagree,
        // the names would be wrong, so the call is refused.
        ensure!(
            layout.parameters.len() == signature.parameters.len()
                && (fact.rest || layout.parameters.len() >= call.arguments.len())
                && layout.result.is_some() == result.value_type().is_some(),
            "the exported layout of {} disagrees with its declaration",
            fact.method
        );
        Ok(result)
    }

    /// The project `toString` that converts an object to text.
    pub fn text_method(target: check::ObjectMethodTarget) -> h::CallTarget {
        h::CallTarget::Project {
            function: h::FunctionId(target.method),
            kind: h::CallableKind::ObjectMethod,
            shape: Some(target.shape),
        }
    }
    /// The text of an array element that converts through its `toString`, and "undefined" when it
    /// is not there: ECMAScript calls no method on `undefined` to make its text. A function of its
    /// own so that the element is read once.
    pub fn element_text(
        &mut self,
        target: check::ObjectMethodTarget,
        element: h::Expr,
    ) -> Result<h::Expr> {
        let origin = element.origin;
        let key = (
            format!("element-text:{}:{}", target.shape.0, target.method),
            "?".to_owned(),
        );
        let function = match self.behaviour_calls.get(&key) {
            Some(existing) => existing.function.id,
            None => {
                let id = self.reserve_deferred_callable()?;
                let present = h::ValueType::object(target.shape);
                let absent = h::ValueType {
                    undefined: true,
                    ..present
                };
                let binding = self.binding("element", absent, false);
                let origin = h::Origin {
                    start: id.0,
                    end: id.0,
                };
                let value = self.expr_of(origin, h::ExprKind::Local(binding.id));
                let undefined = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Undefined));
                let test = self.expr_of(
                    origin,
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictEquality,
                        left: Box::new(value),
                        right: Box::new(undefined),
                    },
                );
                let spelled = self.string_literal(origin, "undefined");
                let spelled = self.statement_of(origin, h::StmtKind::Return(Some(spelled)));
                let check = self.statement_of(
                    origin,
                    h::StmtKind::If {
                        test,
                        yes: Box::new(spelled),
                        no: None,
                    },
                );
                let receiver = self.expr_of(origin, h::ExprKind::Local(binding.id));
                let text = self.expr_of(
                    origin,
                    h::ExprKind::Call {
                        target: Self::text_method(target),
                        receiver: Some(Box::new(receiver)),
                        arguments: Vec::new(),
                    },
                );
                let text = match self
                    .checked
                    .project_calls
                    .method_signatures
                    .get(&crate::check::SourceOffset(target.method))
                    .map(|signature| signature.return_kind)
                {
                    Some(crate::check::ReturnKind::Value(result))
                        if result != h::ValueType::plain(h::ScalarKind::String) =>
                    {
                        let primitive = self.primitive_conversion_text(
                            text,
                            result,
                            h::NumberTextUsage::Value,
                        )?;
                        self.expr_of(
                            origin,
                            h::ExprKind::Template {
                                quasis: vec!["".into(), "".into()],
                                expressions: vec![primitive],
                            },
                        )
                    }
                    _ => text,
                };
                let text = self.statement_of(origin, h::StmtKind::Return(Some(text)));
                let function = h::Function {
                    id,
                    is_async: false,
                    kind: h::CallableKind::FreeFunction,
                    parameters: vec![h::Parameter {
                        binding: binding.id,
                        name: binding.name.clone(),
                        ty: absent,
                        initialization: h::ParameterInit::Required,
                        stable_reference: false,
                    }],
                    return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::String)),
                    body: h::Block {
                        bindings: Vec::new(),
                        statements: vec![check, text],
                    },
                    object_shape: None,
                    object_fields: None,
                    default_locals: Vec::new(),
                    never: false,
                };
                self.behaviour_calls
                    .insert(key, BehaviourCallFunction { function });
                self.element_texts.insert(id, absent);
                id
            }
        };
        Ok(self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: vec![element],
            },
        ))
    }
    fn behaviour_call_function(
        &mut self,
        identity: TransportIdentity<'_>,
        prefix: &TypeIdPrefix,
        layout: &check::BehaviourLayout,
        signature: &check::MethodSignature,
        checked_result: &CheckedCallResult,
        variant: (bool, &[usize], bool),
    ) -> Result<h::FunctionId> {
        let (hands_over, own_positions, dropped) = variant;
        let async_peer = matches!(checked_result, CheckedCallResult::Async(_));
        let result = checked_result.value_type();
        // A call that hands its records over is checked against two spellings, so it has a
        // function of its own; `!` is in no method name. A call that hands over its own handle
        // types that parameter as the handle, which another call of the method does not.
        let key = (
            identity.class.to_owned(),
            format!(
                "{}{}{}{}",
                identity.method,
                if hands_over { "!" } else { "" },
                if dropped { "?" } else { "" },
                own_positions
                    .iter()
                    .map(|position| format!("^{position}"))
                    .collect::<String>()
            ),
        );
        if let Some(existing) = self.behaviour_calls.get(&key) {
            let id = existing.function.id;
            if let Some(abi) = self.behaviour_call_abis.get_mut(&id)
                && (abi.nominal.as_ref() != identity.nominal
                    || abi.owner_reference.as_ref() != identity.owner_reference)
            {
                // A shared helper cannot authenticate two different declarations.
                abi.nominal = None;
                abi.owner_reference = None;
            }
            return Ok(id);
        }
        let id = self.reserve_deferred_callable()?;
        let ty = identity.receiver;
        let target = self.binding("target", ty, false);
        let argument_bindings: Vec<_> = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| {
                self.binding(&format!("argument{index}"), parameter.ty, false)
            })
            .collect();
        let origin = h::Origin {
            start: id.0,
            end: id.0,
        };
        let string = h::ValueType::plain(h::ScalarKind::String);
        // The variables the result is read from, which the call clears first.
        let variables = std::cell::RefCell::new(Vec::new());
        let read = |this: &mut Self, name: &str, result: h::ValueType| {
            variables.borrow_mut().push((name.to_owned(), result));
            let name = this.string_literal(origin, name);
            this.event_receiver_call(
                &target,
                origin,
                "GetProgramVariable",
                GET_VARIABLE,
                vec![string],
                Some(result),
                vec![name],
            )
        };
        let interface = prefix.kind == TypeIdKind::Interface;
        let transport = if interface || async_peer {
            layout.label.clone()
        } else {
            abi::typed_label(&layout.label)
        };
        let fragment = |this: &Self, owns: bool| {
            abi::fragment(
                &transport,
                layout
                    .parameters
                    .iter()
                    .map(String::as_str)
                    .zip(&signature.parameters)
                    .map(|(name, parameter)| {
                        (
                            name,
                            record_arguments::parameter_kind(
                                &this.checked.object_facts,
                                parameter.ty,
                                owns,
                            ),
                        )
                    }),
                match (&layout.result, result) {
                    (Some(name), Some(ty)) => Some((
                        name.as_str(),
                        record_arguments::result_kind_name(&this.checked.object_facts, ty),
                    )),
                    _ => None,
                },
            )
        };
        // Why no test that the callee lists one of these: the Unity build compares every program it
        // holds with every call, and refuses a wrong one before anything runs.
        let mut accepted = vec![fragment(self, false)];
        if hands_over {
            // The callee lists the method as the owner of its records when it keeps or changes
            // them, which only a call that hands over literals may reach.
            accepted.push(fragment(self, true));
        }
        let write = |this: &mut Self, name: &str, ty, value| {
            let variable = this.string_literal(origin, name);
            let write =
                this.argument_write_call(&target, origin, vec![string, ty], vec![variable, value]);
            this.statement_of(origin, h::StmtKind::Eval(write))
        };
        let ArgumentWrites {
            statements: mut writes,
            arrays,
            owner_arguments,
        } = self.argument_writes(origin, &write, layout, &argument_bindings, signature)?;
        if async_peer {
            let context = self.expr_of(
                origin,
                h::ExprKind::Get {
                    target: h::FieldTarget::Behavior(h::ASYNC_PEER_CONTEXT),
                    receiver: None,
                },
            );
            writes.push(write(
                self,
                h::ASYNC_PEER_STAGE_SYMBOL,
                h::ValueType::builtin(h::BuiltinKind::Promise),
                context,
            ));
        }
        let name = self.string_literal(origin, &transport);
        let send = self.event_receiver_call(
            &target,
            origin,
            "SendCustomEvent",
            SEND_EVENT,
            vec![string],
            None,
            vec![name],
        );
        let send = self.statement_of(origin, h::StmtKind::Eval(send));
        // The callee's completion becomes this program's own, with the packet it recorded.
        let receiver = self.expr_of(origin, h::ExprKind::Local(target.id));
        let propagate = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PropagateCompletion),
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
        );
        let propagate = self.statement_of(origin, h::StmtKind::Eval(propagate));
        let mut statements = Vec::new();
        let mut bindings: Vec<_> = arrays.iter().map(|array| array.binding.clone()).collect();
        if !arrays.is_empty() {
            statements.push(self.statement_of(origin, h::StmtKind::Declare(arrays)));
        }
        statements.extend(writes);
        let send_at = statements.len();
        statements.extend([send, propagate]);
        // The result is read after a normal completion only: an abrupt one raised above.
        let (checked, scalar_array_reads) = if dropped {
            (false, Vec::new())
        } else {
            self.read_call_result(
                origin,
                &read,
                layout,
                checked_result,
                &mut statements,
                &mut bindings,
            )?
        };
        let clears = self.clear_variables(&target, origin, variables.take());
        statements.splice(send_at..send_at, clears);
        let mut parameters = vec![h::Parameter {
            binding: target.id,
            name: target.name.clone(),
            ty,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        }];
        parameters.extend(argument_bindings.iter().map(|binding| h::Parameter {
            binding: binding.id,
            name: binding.name.clone(),
            ty: binding.declared,
            initialization: h::ParameterInit::Required,
            stable_reference: false,
        }));
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters,
            return_kind: if async_peer {
                h::ReturnKind::Value(h::ValueType::builtin(h::BuiltinKind::Promise))
            } else {
                result
                    .filter(|_| !dropped)
                    .map_or(h::ReturnKind::Void, h::ReturnKind::Value)
            },
            body: h::Block {
                bindings,
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls
            .insert(key, BehaviourCallFunction { function });
        self.behaviour_call_helpers.insert(id);
        self.behaviour_call_abis.insert(
            id,
            h::BehaviourCallAbi {
                owner_arguments,
                owner_reference: identity.owner_reference.cloned(),
                own_handle_arguments: own_positions.to_vec(),
                nominal: identity.nominal.cloned(),
                target_prefix: prefix.text(),
                label: layout.label.clone(),
                accepted,
                scalar_array_reads,
                requires_result_presence: false,
                foreign_element_writes: abi::foreign_element_writes(
                    &self.checked.object_facts,
                    signature.parameters.iter().map(|p| p.ty),
                ),
            },
        );
        if checked {
            self.checked_results.insert(id);
        }
        Ok(id)
    }

    /// A transport forwards a received identity or publishes an exact local allocation.
    fn owner_reference_arguments(
        &mut self,
        origin: h::Origin,
        view: h::ViewId,
        read: &dyn Fn(&mut Self) -> h::Expr,
    ) -> Result<(h::Expr, h::Expr)> {
        let role = &self.checked.object_facts.owner_reference_views[&view].role;
        let value = read(self);
        let pair = check::owner_reference_transport();
        match role {
            check::owner_references::Role::Owner(_) => {
                let owner = self.own_handle(origin);
                let publish_owner = self.own_handle(origin);
                let token = self.expr_of(
                    origin,
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::OwnerReference {
                            layout: h::OwnerReferenceLayout::View(view),
                            resolve: false,
                        }),
                        receiver: None,
                        arguments: vec![value, publish_owner],
                    },
                );
                Ok((owner, token))
            }
            check::owner_references::Role::Remote => {
                let Some(h::PayloadKind::Native(kind)) = pair.owner_type().payload else {
                    unreachable!()
                };
                let owner = self.expr_of(
                    origin,
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::OwnerReferenceReadOwner {
                            view,
                            kind,
                        }),
                        receiver: None,
                        arguments: vec![value],
                    },
                );
                let source = read(self);
                let token = self.expr_of(
                    origin,
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::OwnerReferenceReadToken { view }),
                        receiver: None,
                        arguments: vec![source],
                    },
                );
                Ok((owner, token))
            }
        }
    }

    /// The statements that write each argument to the callee's variables, and the locals they read arrays from.
    fn argument_writes(
        &mut self,
        origin: h::Origin,
        write: &dyn Fn(&mut Self, &str, h::ValueType, h::Expr) -> h::Stmt,
        layout: &check::BehaviourLayout,
        argument_bindings: &[h::Binding],
        signature: &check::MethodSignature,
    ) -> Result<ArgumentWrites> {
        let mut copy_slot = |b: &mut Self, name: &str, ty, value| Ok(write(b, name, ty, value));
        let mut writes = Vec::new();
        let mut arrays = Vec::new();
        let mut array_count = 0;
        let mut owner_arguments = Vec::new();
        for (position, ((name, binding), parameter)) in layout
            .parameters
            .iter()
            .zip(argument_bindings)
            .zip(&signature.parameters)
            .enumerate()
        {
            let form = record_arguments::layout(&self.checked.object_facts, parameter.ty)
                .ok_or_else(|| anyhow::anyhow!("an admitted parameter has a layout"))?;
            let (shape, fields, nullable) = match form {
                // An array of records travels as columns named from the parameter's variable.
                record_arguments::Layout::Rows(rows) => {
                    let read =
                        |this: &mut Self| this.expr_of(origin, h::ExprKind::Local(binding.id));
                    let (declared, written) = self.rows_statements(
                        origin,
                        &mut copy_slot,
                        name,
                        &read,
                        &rows,
                        &mut array_count,
                    )?;
                    arrays.extend(declared);
                    writes.extend(written);
                    continue;
                }
                record_arguments::Layout::Record {
                    shape,
                    fields,
                    nullable,
                } => (shape, fields, nullable),
                // An array travels as a copy in two variables, as an array field of a record does.
                record_arguments::Layout::Array(kind) => {
                    for (name, ty, value) in self.array_writes(origin, name, kind, binding) {
                        writes.push(write(self, &name, ty, value));
                    }
                    continue;
                }
                record_arguments::Layout::OwnerReference { view, nullable } => {
                    let read = |b: &mut Self| b.expr_of(origin, h::ExprKind::Local(binding.id));
                    let (owner, token) = self.owner_reference_arguments(origin, view, &read)?;
                    let (owner_name, allocation_name) =
                        record_arguments::owner_reference_variables(name);
                    owner_arguments.push(h::OwnerReferenceArgument {
                        position,
                        wire: owner_name.clone(),
                        local_owner: matches!(
                            self.checked.object_facts.owner_reference_views[&view].role,
                            check::owner_references::Role::Owner(_)
                        ),
                    });
                    let pair = check::owner_reference_transport();
                    let pair_writes = vec![
                        write(self, &owner_name, pair.owner_type(), owner),
                        write(
                            self,
                            &allocation_name,
                            h::owner_reference_wire_type(),
                            token,
                        ),
                    ];
                    if nullable {
                        let present = self.present_test(origin, &read, false);
                        writes.push(write(
                            self,
                            &format!("{name}{}", catalog::PRESENCE_SUFFIX),
                            h::ValueType::plain(h::ScalarKind::Boolean),
                            present,
                        ));
                        writes.push(self.guarded(origin, &read, false, Vec::new(), pair_writes));
                    } else {
                        writes.extend(pair_writes);
                    }
                    continue;
                }
                // The callee holds the object the caller holds.
                record_arguments::Layout::Reference(_) => {
                    let value = self.expr_of(origin, h::ExprKind::Local(binding.id));
                    writes.push(write(self, name, parameter.ty, value));
                    continue;
                }
                record_arguments::Layout::Value(_) | record_arguments::Layout::Optional(_) => {
                    let read =
                        |this: &mut Self| this.expr_of(origin, h::ExprKind::Local(binding.id));
                    for (name, ty, value) in
                        self.carrier_writes(origin, name, parameter.ty, binding.declared, &read)
                    {
                        writes.push(write(self, &name, ty, value));
                    }
                    continue;
                }
            };
            // A record is written field by field, each read at the call: a field is a data
            // property, so reading it again for its presence flag runs no code.
            let record = |this: &mut Self| this.expr_of(origin, h::ExprKind::Local(binding.id));
            let (held_arrays, fields) = self.record_statements(
                origin,
                &mut copy_slot,
                name,
                &record,
                shape,
                &fields,
                &mut array_count,
            )?;
            if !nullable {
                arrays.extend(held_arrays);
                writes.extend(fields);
                continue;
            }
            // A record that may be null: the flag says whether it is there, and its fields are
            // read and written only when it is. The callee reads them under the same flag, so
            // what an earlier call left in the variables is not seen.
            let present = self.present_test(origin, &record, false);
            writes.push(write(
                self,
                &format!("{name}{}", catalog::PRESENCE_SUFFIX),
                h::ValueType::plain(h::ScalarKind::Boolean),
                present,
            ));
            writes.push(self.guarded(origin, &record, false, held_arrays, fields));
        }
        Ok(ArgumentWrites {
            statements: writes,
            arrays,
            owner_arguments,
        })
    }

    /// The statement that returns the callee's result, read after a normal completion; whether the read is checked.
    #[allow(clippy::too_many_arguments)]
    fn read_call_result(
        &mut self,
        origin: h::Origin,
        read: &dyn Fn(&mut Self, &str, h::ValueType) -> h::Expr,
        layout: &check::BehaviourLayout,
        result: &CheckedCallResult,
        statements: &mut Vec<h::Stmt>,
        bindings: &mut Vec<h::Binding>,
    ) -> Result<(bool, Vec<h::ScalarArrayRead>)> {
        let mut checked = false;
        let mut receipts = Vec::new();
        if matches!(result, CheckedCallResult::Async(_)) {
            // A callee that did not run published no promise, and so never settles one. Why not
            // a rejected one: its author threw nothing.
            let promise = h::ValueType::builtin(h::BuiltinKind::Promise);
            // Why read as the array a Promise is held in: a read typed as a Promise that may be
            // null answers one the callee published as absent.
            let held =
                h::ValueType::native(h::NativeKind::External(h::ExternalType(&h::BOXED_ARRAY)));
            let held = h::ValueType { null: true, ..held };
            let published = read(self, h::ASYNC_PEER_RESULT_SYMBOL, held);
            let pending = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseExecutorCell {
                        may_pend: true,
                    }),
                    receiver: None,
                    arguments: Vec::new(),
                },
            );
            let null = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
            let unpublished = self.expr_of(
                origin,
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(published),
                    right: Box::new(null),
                },
            );
            let published = read(self, h::ASYNC_PEER_RESULT_SYMBOL, promise);
            let value = self.expr_of(
                origin,
                h::ExprKind::Conditional {
                    test: Box::new(unpublished),
                    yes: Box::new(pending),
                    no: Box::new(published),
                },
            );
            statements.push(self.statement_of(origin, h::StmtKind::Return(Some(value))));
        } else if let (Some(name), CheckedCallResult::Value(ty, carrier)) = (&layout.result, result)
        {
            let ty = *ty;
            if carrier.presence {
                let present = read(
                    self,
                    &record_arguments::result_presence_variable(name),
                    h::ValueType::plain(h::ScalarKind::Boolean),
                );
                let absent = self.expr_of(
                    origin,
                    h::ExprKind::Unary {
                        operator: h::UnaryOperator::LogicalNot,
                        argument: Box::new(present),
                    },
                );
                let null = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
                let return_null = self.statement_of(origin, h::StmtKind::Return(Some(null)));
                statements.push(self.statement_of(
                    origin,
                    h::StmtKind::If {
                        test: absent,
                        yes: Box::new(return_null),
                        no: None,
                    },
                ));
            }
            // Testing the wire on the present path proves nothing about the nullable helper's
            // other return path.
            checked = match &carrier.form {
                Layout::Array(_) => !ty.null,
                Layout::Value(catalog::ParameterCarrier::One(..)) => guarded_string(ty),
                _ => false,
            };
            let value = match &carrier.form {
                // The variable's null is the absent result.
                Layout::Reference(_) => read(self, name, ty),
                // The callee wrote the variables of the layout; the caller builds its own value,
                // and the decoder says what an unwritten variable reads as.
                form => {
                    let (value, read) = assembly::read_returned_value(
                        self,
                        origin,
                        read,
                        name,
                        form,
                        (bindings, statements),
                    )?;
                    if !matches!(form, Layout::Array(_)) || !ty.null && !carrier.presence {
                        receipts = read;
                    }
                    value
                }
            };
            statements.push(self.statement_of(origin, h::StmtKind::Return(Some(value))));
        }
        Ok((checked, receipts))
    }

    /// The statements that write the variables of the fields of the record `shape` that `record`
    /// reads, and the locals they read the arrays of (the backend narrows a local that may be
    /// undefined and not a field of a record). A nested record that may be null is written under
    /// a test of its flag: its fields are read only when it is there.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::frontend) fn record_statements(
        &mut self,
        origin: h::Origin,
        write: &mut WriteRecordSlot<'_, 'source>,
        name: &str,
        record: &dyn Fn(&mut Self) -> h::Expr,
        shape: h::ShapeId,
        fields: &[record_arguments::Field],
        array_count: &mut usize,
    ) -> Result<(Vec<h::Declaration>, Vec<h::Stmt>)> {
        let mut held_arrays = Vec::new();
        let mut statements = Vec::new();
        for field in fields {
            if let Some(variable) = field.property_variable(name) {
                let receiver = record(self);
                let presence = self.expr_of(
                    origin,
                    h::ExprKind::Get {
                        target: h::FieldTarget::ObjectPresence {
                            shape,
                            field: h::FieldId(field.identity()),
                            effect: h::PropertyPresenceEffect::Ordinary,
                        },
                        receiver: Some(Box::new(receiver)),
                    },
                );
                statements.push(write(
                    self,
                    &variable,
                    h::ValueType::plain(h::ScalarKind::Boolean),
                    presence,
                )?);
            }
            let read = |this: &mut Self| {
                let record = record(this);
                this.expr_of(
                    origin,
                    h::ExprKind::Get {
                        target: h::FieldTarget::Object {
                            shape,
                            field: h::FieldId(field.identity()),
                        },
                        receiver: Some(Box::new(record)),
                    },
                )
            };
            let leaf = match field {
                record_arguments::Field::Group(group) => {
                    let Some(flag) = group.flag else {
                        let (nested_arrays, nested) = self.record_statements(
                            origin,
                            write,
                            name,
                            &read,
                            group.shape,
                            &group.fields,
                            array_count,
                        )?;
                        held_arrays.extend(nested_arrays);
                        statements.extend(nested);
                        continue;
                    };
                    // Why a local: the backend narrows a local that may be null and not a field
                    // of a record. It is read where the record that holds it is known to be
                    // there, which is where this block runs.
                    let held = self.binding(&format!("record{array_count}"), group.ty, false);
                    *array_count += 1;
                    let initializer = read(self);
                    held_arrays.push(h::Declaration {
                        binding: held.clone(),
                        initializer,
                    });
                    let local = |this: &mut Self| this.expr_of(origin, h::ExprKind::Local(held.id));
                    let (nested_arrays, nested) = self.record_statements(
                        origin,
                        write,
                        name,
                        &local,
                        group.shape,
                        &group.fields,
                        array_count,
                    )?;
                    let present = self.present_test(origin, &local, group.ty.undefined);
                    statements.push(write(
                        self,
                        &record_arguments::variable(name, flag),
                        h::ValueType::plain(h::ScalarKind::Boolean),
                        present,
                    )?);
                    statements.push(self.guarded(
                        origin,
                        &local,
                        group.ty.undefined,
                        nested_arrays,
                        nested,
                    ));
                    continue;
                }
                record_arguments::Field::Rows(rows) => {
                    let base = record_arguments::variable(name, rows.index);
                    let (declared, written) =
                        self.rows_statements(origin, write, &base, &read, rows, array_count)?;
                    held_arrays.extend(declared);
                    statements.extend(written);
                    continue;
                }
                record_arguments::Field::Leaf(leaf) => leaf,
            };
            let variable = record_arguments::variable(name, leaf.index);
            let written = match record_arguments::leaf_carrier(leaf.ty) {
                Some(record_arguments::LeafCarrier::Optional {
                    value: catalog::ParameterCarrier::One(ty, ..),
                    absent,
                }) => self.optional_writes(origin, &variable, ty, absent, &read),
                Some(record_arguments::LeafCarrier::NullableOptional(_)) => {
                    let defined = self.present_test(origin, &read, true);
                    let nullable = |this: &mut Self| {
                        let value = read(this);
                        let null = this.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
                        this.expr_of(
                            origin,
                            h::ExprKind::Logical {
                                operator: h::LogicalOperator::Coalesce,
                                left: Box::new(value),
                                right: Box::new(null),
                            },
                        )
                    };
                    let ty = record_arguments::present(leaf.ty);
                    let mut writes = self.carrier_writes(origin, &variable, ty, ty, &nullable);
                    writes.push((
                        format!("{variable}{}", record_arguments::DEFINED_SUFFIX),
                        h::ValueType::plain(h::ScalarKind::Boolean),
                        defined,
                    ));
                    writes
                }
                Some(
                    record_arguments::LeafCarrier::Array(kind)
                    | record_arguments::LeafCarrier::OptionalArray(kind),
                ) => {
                    // Why a local: the backend narrows a local that may be undefined and not a
                    // field of a record.
                    let held = self.binding(&format!("array{array_count}"), leaf.ty, false);
                    *array_count += 1;
                    let initializer = read(self);
                    held_arrays.push(h::Declaration {
                        binding: held.clone(),
                        initializer,
                    });
                    self.array_writes(origin, &variable, kind, &held)
                }
                _ => self.carrier_writes(origin, &variable, leaf.ty, leaf.ty, &read),
            };
            for (name, ty, value) in written {
                statements.push(write(self, &name, ty, value)?);
            }
        }
        Ok((held_arrays, statements))
    }

    /// The statements that write the columns of an array of records that `read` reads: one
    /// fixed array per leaf of the element, and a Boolean one for each leaf that may be null or
    /// undefined, all named from `base`. The elements are appended to a JavaScript array per
    /// column in one loop and the arrays are copied at the end, which keeps the columns the same
    /// length. Returns the locals that the loop fills and the statements that run it and write
    /// the variables.
    pub(in crate::frontend) fn rows_statements(
        &mut self,
        origin: h::Origin,
        write: &mut WriteRecordSlot<'_, 'source>,
        base: &str,
        read: &dyn Fn(&mut Self) -> h::Expr,
        rows: &record_arguments::Rows,
        array_count: &mut usize,
    ) -> Result<(Vec<h::Declaration>, Vec<h::Stmt>)> {
        let mut declarations = Vec::new();
        // Why a local: the loop and the length read the array once, and the backend narrows a
        // local and not a field.
        let held = self.binding(&format!("rows{array_count}"), rows.ty, false);
        *array_count += 1;
        let initializer = read(self);
        declarations.push(h::Declaration {
            binding: held.clone(),
            initializer,
        });
        let element = self.binding(
            &format!("element{array_count}"),
            h::ValueType {
                payload: Some(h::PayloadKind::Object(rows.shape)),
                null: false,
                undefined: false,
            },
            false,
        );
        *array_count += 1;
        let mut joined: Vec<Joined> = Vec::new();
        let leaves = record_arguments::element_leaves(rows.shape, &rows.fields);
        let mut columns: Vec<Column> = Vec::new();
        let mut pushes = Vec::new();
        for element_leaf in &leaves {
            self.leaf_columns(
                origin,
                base,
                element.id,
                element_leaf,
                array_count,
                &mut pushes,
                &mut columns,
                &mut joined,
            );
        }
        // An array of records inside an element: the elements of every outer element are appended
        // to one array, which is written as columns of its own after the loop, and the count of
        // each outer element goes to a column of this one.
        let mut inner: Vec<(String, h::Binding, &record_arguments::Rows)> = Vec::new();
        for element_rows in record_arguments::element_rows(rows.shape, &rows.fields) {
            let variable = record_arguments::variable(base, element_rows.rows.index);
            let path = element_rows.path.clone();
            let element_id = element.id;
            let reads = move |this: &mut Self| {
                let mut value = this.expr_of(origin, h::ExprKind::Local(element_id));
                for (shape, identity) in &path {
                    value = this.expr_of(
                        origin,
                        h::ExprKind::Get {
                            target: h::FieldTarget::Object {
                                shape: *shape,
                                field: h::FieldId(*identity),
                            },
                            receiver: Some(Box::new(value)),
                        },
                    );
                }
                value
            };
            let flat = self.binding(&format!("inner{array_count}"), element_rows.rows.ty, false);
            *array_count += 1;
            let inner_element = self.binding(
                &format!("inner_element{array_count}"),
                h::ValueType {
                    payload: Some(h::PayloadKind::Object(element_rows.rows.shape)),
                    null: false,
                    undefined: false,
                },
                false,
            );
            *array_count += 1;
            let element_read = self.expr_of(origin, h::ExprKind::Local(inner_element.id));
            let flat_read = self.expr_of(origin, h::ExprKind::Local(flat.id));
            let push = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(flat_read)),
                    arguments: vec![element_read],
                },
            );
            let push = self.statement_of(origin, h::StmtKind::Eval(push));
            let iterable = reads(self);
            pushes.push(self.statement_of(
                origin,
                h::StmtKind::ForOf {
                    binding: h::ForOfBinding::new(inner_element),
                    iterable,
                    body: Box::new(push),
                },
            ));
            let array = reads(self);
            let count = self.expr_of(
                origin,
                h::ExprKind::Get {
                    target: h::FieldTarget::ArrayLength,
                    receiver: Some(Box::new(array)),
                },
            );
            let local = self.binding(
                &format!("column{array_count}"),
                h::ValueType::array(h::ArrayElementKind::Scalar(
                    h::NativeArrayKind::Number.element(),
                )),
                false,
            );
            *array_count += 1;
            let local_read = self.expr_of(origin, h::ExprKind::Local(local.id));
            let push = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(local_read)),
                    arguments: vec![count],
                },
            );
            pushes.push(self.statement_of(origin, h::StmtKind::Eval(push)));
            columns.push(Column {
                variable: format!("{variable}{}", catalog::COUNTS_SUFFIX),
                kind: h::NativeArrayKind::Number,
                local,
            });
            inner.push((variable, flat, element_rows.rows));
        }
        for column in &columns {
            let empty = self.expr_of(
                origin,
                h::ExprKind::Array {
                    element: h::ArrayElementKind::Scalar(column.kind.element()),
                    items: Vec::new(),
                },
            );
            declarations.push(h::Declaration {
                binding: column.local.clone(),
                initializer: empty,
            });
        }
        for join in &joined {
            let Some(h::PayloadKind::Array(element)) = join.flat.declared.payload else {
                unreachable!("an array leaf has an array type");
            };
            // Why not an array literal: `concat` answers an array that may have holes, which a
            // local that starts as a literal (and so has none) cannot be given.
            let zero = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Number(0.0)));
            let empty = self.expr_of(
                origin,
                h::ExprKind::New {
                    target: h::NewTarget::Array(element),
                    arguments: vec![zero],
                },
            );
            declarations.push(h::Declaration {
                binding: join.flat.clone(),
                initializer: empty,
            });
        }
        let iterable = self.expr_of(origin, h::ExprKind::Local(held.id));
        let body = self.statement_of(
            origin,
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: pushes,
            }),
        );
        let mut statements = vec![self.statement_of(
            origin,
            h::StmtKind::ForOf {
                binding: h::ForOfBinding::new(element),
                iterable,
                body: Box::new(body),
            },
        )];
        for column in &columns {
            let local = self.expr_of(origin, h::ExprKind::Local(column.local.id));
            let copy = self.expr_of(
                origin,
                h::ExprKind::New {
                    target: h::NewTarget::NativeArrayOfElements(column.kind),
                    arguments: vec![local],
                },
            );
            statements.push(write(
                self,
                &column.variable,
                h::ValueType::native_array(column.kind),
                copy,
            )?);
        }
        for join in &joined {
            for (name, ty, value) in
                self.array_writes(origin, &join.variable, join.carried, &join.flat)
            {
                statements.push(write(self, &name, ty, value)?);
            }
        }
        for (variable, flat, nested) in inner {
            // Why the array is declared with the others and filled by the loop in place: the
            // declaration of the nested array's own local reads it before the loop has run.
            let empty = self.expr_of(
                origin,
                h::ExprKind::Array {
                    element: match nested.ty.payload {
                        Some(h::PayloadKind::Array(element)) => element,
                        _ => unreachable!("an array of records has an array type"),
                    },
                    items: Vec::new(),
                },
            );
            declarations.push(h::Declaration {
                binding: flat.clone(),
                initializer: empty,
            });
            let read_flat =
                move |this: &mut Self| this.expr_of(origin, h::ExprKind::Local(flat.id));
            let (nested_declarations, nested_statements) =
                self.rows_statements(origin, write, &variable, &read_flat, nested, array_count)?;
            declarations.extend(nested_declarations);
            statements.extend(nested_statements);
        }
        Ok((declarations, statements))
    }

    /// The columns one leaf of an element adds: the pushes of the loop and the arrays they fill.
    #[allow(clippy::too_many_arguments)]
    fn leaf_columns(
        &mut self,
        origin: h::Origin,
        base: &str,
        element_id: h::BindingId,
        element_leaf: &record_arguments::ElementLeaf<'_>,
        array_count: &mut usize,
        pushes: &mut Vec<h::Stmt>,
        columns: &mut Vec<Column>,
        joined: &mut Vec<Joined>,
    ) {
        let plan = record_arguments::column_plan(element_leaf.leaf.ty)
            .expect("an element's leaves have a column plan");
        let variable = record_arguments::variable(base, element_leaf.leaf.index);
        let path = element_leaf.path.clone();
        let reads = {
            let path = path.clone();
            move |this: &mut Self| {
                let mut value = this.expr_of(origin, h::ExprKind::Local(element_id));
                for (shape, identity) in &path {
                    value = this.expr_of(
                        origin,
                        h::ExprKind::Get {
                            target: h::FieldTarget::Object {
                                shape: *shape,
                                field: h::FieldId(*identity),
                            },
                            receiver: Some(Box::new(value)),
                        },
                    );
                }
                value
            }
        };
        if element_leaf.leaf.property == record_arguments::Property::Flag {
            let mut receiver = self.expr_of(origin, h::ExprKind::Local(element_id));
            let (last, prefix) = path.split_last().expect("leaf path");
            for (shape, identity) in prefix {
                receiver = self.expr_of(
                    origin,
                    h::ExprKind::Get {
                        target: h::FieldTarget::Object {
                            shape: *shape,
                            field: h::FieldId(*identity),
                        },
                        receiver: Some(Box::new(receiver)),
                    },
                );
            }
            let presence = self.expr_of(
                origin,
                h::ExprKind::Get {
                    target: h::FieldTarget::ObjectPresence {
                        shape: last.0,
                        field: h::FieldId(last.1),
                        effect: h::PropertyPresenceEffect::Ordinary,
                    },
                    receiver: Some(Box::new(receiver)),
                },
            );
            let local = self.binding(
                &format!("column{array_count}"),
                h::ValueType::array(h::ArrayElementKind::Scalar(h::ScalarKind::Boolean)),
                false,
            );
            *array_count += 1;
            let local_read = self.expr_of(origin, h::ExprKind::Local(local.id));
            let push = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(local_read)),
                    arguments: vec![presence],
                },
            );
            pushes.push(self.statement_of(origin, h::StmtKind::Eval(push)));
            columns.push(Column {
                variable: format!("{variable}{}", record_arguments::PROPERTY_SUFFIX),
                kind: h::NativeArrayKind::Boolean,
                local,
            });
        }
        if let Some(carried) = plan.carried {
            // The count of each array in one column, and the arrays themselves joined by
            // `concat`, which keeps the holes of each.
            let flat = self.binding(
                &format!("joined{array_count}"),
                record_arguments::present(element_leaf.leaf.ty),
                true,
            );
            *array_count += 1;
            // An array that may be undefined is written as an empty one, and its flag column
            // says it was not there.
            let stand_in = |this: &mut Self, array: h::Expr| {
                if plan.absent.is_none() {
                    return array;
                }
                let empty = this.expr_of(
                    origin,
                    h::ExprKind::Array {
                        element: h::ArrayElementKind::Scalar(match carried {
                            catalog::CarriedArray::Scalars(kind) => kind.element(),
                            catalog::CarriedArray::References(_)
                            | catalog::CarriedArray::Jagged(_) => {
                                unreachable!("an optional array leaf holds scalars")
                            }
                        }),
                        items: Vec::new(),
                    },
                );
                this.expr_of(
                    origin,
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Coalesce,
                        left: Box::new(array),
                        right: Box::new(empty),
                    },
                )
            };
            let flat_read = self.expr_of(origin, h::ExprKind::Local(flat.id));
            let array = reads(self);
            let array = stand_in(self, array);
            let joined_with = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayConcat { elements: 0 }),
                    receiver: Some(Box::new(flat_read)),
                    arguments: vec![array],
                },
            );
            let assign = self.expr_of(
                origin,
                h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Assign,
                    target: h::Place::Local(flat.id),
                    value: Box::new(joined_with),
                },
            );
            pushes.push(self.statement_of(origin, h::StmtKind::Eval(assign)));
            let array = reads(self);
            let array = stand_in(self, array);
            let count = self.expr_of(
                origin,
                h::ExprKind::Get {
                    target: h::FieldTarget::ArrayLength,
                    receiver: Some(Box::new(array)),
                },
            );
            let local = self.binding(
                &format!("column{array_count}"),
                h::ValueType::array(h::ArrayElementKind::Scalar(plan.kind.element())),
                false,
            );
            *array_count += 1;
            let local_read = self.expr_of(origin, h::ExprKind::Local(local.id));
            let push = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(local_read)),
                    arguments: vec![count],
                },
            );
            pushes.push(self.statement_of(origin, h::StmtKind::Eval(push)));
            columns.push(Column {
                variable: format!("{variable}{}", catalog::COUNTS_SUFFIX),
                kind: plan.kind,
                local,
            });
            if plan.absent.is_some() {
                let value = reads(self);
                let absent = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Undefined));
                let present = self.expr_of(
                    origin,
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictInequality,
                        left: Box::new(value),
                        right: Box::new(absent),
                    },
                );
                let local = self.binding(
                    &format!("column{array_count}"),
                    h::ValueType::array(h::ArrayElementKind::Scalar(
                        h::NativeArrayKind::Boolean.element(),
                    )),
                    false,
                );
                *array_count += 1;
                let local_read = self.expr_of(origin, h::ExprKind::Local(local.id));
                let push = self.expr_of(
                    origin,
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::ArrayPush),
                        receiver: Some(Box::new(local_read)),
                        arguments: vec![present],
                    },
                );
                pushes.push(self.statement_of(origin, h::StmtKind::Eval(push)));
                columns.push(Column {
                    variable: format!("{variable}{}", catalog::PRESENCE_SUFFIX),
                    kind: h::NativeArrayKind::Boolean,
                    local,
                });
            }
            joined.push(Joined {
                variable,
                carried,
                flat,
            });
            return;
        }
        let field = reads;
        let mut values = vec![(variable.clone(), plan.kind, {
            let value = field(self);
            match &plan.absent {
                Some((stand_in, _)) => {
                    let stand_in = self.expr_of(origin, h::ExprKind::Literal(stand_in.clone()));
                    self.expr_of(
                        origin,
                        h::ExprKind::Logical {
                            operator: h::LogicalOperator::Coalesce,
                            left: Box::new(value),
                            right: Box::new(stand_in),
                        },
                    )
                }
                None => value,
            }
        })];
        if let Some((_, read_as)) = &plan.absent {
            let value = field(self);
            let absent = self.expr_of(origin, h::ExprKind::Literal(read_as.clone()));
            let present = self.expr_of(
                origin,
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(value),
                    right: Box::new(absent),
                },
            );
            values.push((
                format!("{variable}{}", catalog::PRESENCE_SUFFIX),
                h::NativeArrayKind::Boolean,
                present,
            ));
        }
        for (variable, kind, value) in values {
            let local = self.binding(
                &format!("column{array_count}"),
                h::ValueType::array(h::ArrayElementKind::Scalar(kind.element())),
                false,
            );
            *array_count += 1;
            let local_read = self.expr_of(origin, h::ExprKind::Local(local.id));
            let push = self.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayPush),
                    receiver: Some(Box::new(local_read)),
                    arguments: vec![value],
                },
            );
            pushes.push(self.statement_of(origin, h::StmtKind::Eval(push)));
            columns.push(Column {
                variable,
                kind,
                local,
            });
        }
    }

    /// `record !== null`, read afresh.
    fn present_test(
        &mut self,
        origin: h::Origin,
        record: &dyn Fn(&mut Self) -> h::Expr,
        undefined: bool,
    ) -> h::Expr {
        let argument = record(self);
        let absent = if undefined {
            h::Literal::Undefined
        } else {
            h::Literal::Null
        };
        let null = self.expr_of(origin, h::ExprKind::Literal(absent));
        self.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(argument),
                right: Box::new(null),
            },
        )
    }

    /// `if (record !== null) { <held arrays>; <statements> }`.
    fn guarded(
        &mut self,
        origin: h::Origin,
        record: &dyn Fn(&mut Self) -> h::Expr,
        undefined: bool,
        held_arrays: Vec<h::Declaration>,
        statements: Vec<h::Stmt>,
    ) -> h::Stmt {
        let bindings: Vec<_> = held_arrays.iter().map(|a| a.binding.clone()).collect();
        let mut body = Vec::new();
        if !held_arrays.is_empty() {
            body.push(self.statement_of(origin, h::StmtKind::Declare(held_arrays)));
        }
        body.extend(statements);
        let yes = self.statement_of(
            origin,
            h::StmtKind::Block(h::Block {
                bindings,
                statements: body,
            }),
        );
        let test = self.present_test(origin, record, undefined);
        self.statement_of(
            origin,
            h::StmtKind::If {
                test,
                yes: Box::new(yes),
                no: None,
            },
        )
    }

    /// The variables a caller writes for an array field of a record: the fixed array of its
    /// positions, the fixed array that says which of them hold an element and, for a field that
    /// may be undefined, whether the array is there (the arrays of an empty one travel while it
    /// is not). Why the holes travel and are not refused: an array read out of a record has no
    /// known density, and proving one would need every store into the field across the program.
    fn array_writes(
        &mut self,
        origin: h::Origin,
        name: &str,
        kind: catalog::CarriedArray,
        held: &h::Binding,
    ) -> Vec<(String, h::ValueType, h::Expr)> {
        let optional = held.declared.undefined;
        let array = |this: &mut Self| {
            let local = this.expr_of(origin, h::ExprKind::Local(held.id));
            if !optional {
                return local;
            }
            let Some(h::PayloadKind::Array(element)) = held.declared.payload else {
                unreachable!("an array field holds an array");
            };
            let empty = this.expr_of(
                origin,
                h::ExprKind::Array {
                    element,
                    items: Vec::new(),
                },
            );
            this.expr_of(
                origin,
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::Coalesce,
                    left: Box::new(local),
                    right: Box::new(empty),
                },
            )
        };
        let copy = |this: &mut Self, target| {
            let array = array(this);
            this.expr_of(
                origin,
                h::ExprKind::New {
                    target,
                    arguments: vec![array],
                },
            )
        };
        let elements = copy(self, kind.copy_target());
        let presence = copy(self, kind.presence_target());
        let mut written = vec![
            (name.to_owned(), kind.wire(), elements),
            (
                format!("{name}{}", catalog::ELEMENTS_SUFFIX),
                kind.presence_wire(),
                presence,
            ),
        ];
        if optional {
            let local = self.expr_of(origin, h::ExprKind::Local(held.id));
            let undefined = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Undefined));
            let present = self.expr_of(
                origin,
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(local),
                    right: Box::new(undefined),
                },
            );
            written.push((
                format!("{name}{}", catalog::PRESENCE_SUFFIX),
                h::ValueType::plain(h::ScalarKind::Boolean),
                present,
            ));
        }
        written
    }

    /// The variables a caller writes for one carried value: the value itself, or for a nullable
    /// scalar the value (the default while it is absent) and the flag that says which it is.
    /// `read` builds the value afresh for each use.
    pub(in crate::frontend) fn carrier_writes(
        &mut self,
        origin: h::Origin,
        name: &str,
        ty: h::ValueType,
        declared: h::ValueType,
        read: &dyn Fn(&mut Self) -> h::Expr,
    ) -> Vec<(String, h::ValueType, h::Expr)> {
        if let Some((variable, .., absent)) = catalog::carried_optional(ty) {
            return self.optional_writes(origin, name, variable, absent, read);
        }
        match catalog::carried_parameter(ty).expect("the call checked that every value is carried")
        {
            catalog::ParameterCarrier::Presence(kind, absent) => {
                let argument = read(self);
                let fallback = self.expr_of(origin, h::ExprKind::Literal(absent));
                let value = self.expr_of(
                    origin,
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Coalesce,
                        left: Box::new(argument),
                        right: Box::new(fallback),
                    },
                );
                let argument = read(self);
                let null = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
                let present = self.expr_of(
                    origin,
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictInequality,
                        left: Box::new(argument),
                        right: Box::new(null),
                    },
                );
                vec![
                    (name.to_owned(), h::ValueType::plain(kind), value),
                    (
                        format!("{name}{}", catalog::PRESENCE_SUFFIX),
                        h::ValueType::plain(h::ScalarKind::Boolean),
                        present,
                    ),
                ]
            }
            catalog::ParameterCarrier::One(..) => vec![(name.to_owned(), declared, read(self))],
        }
    }

    /// The variables a caller writes for a parameter or a record field that may be undefined: the
    /// value (the literal `absent` while it is undefined) and the flag that says which it is.
    fn optional_writes(
        &mut self,
        origin: h::Origin,
        name: &str,
        ty: h::ValueType,
        absent: h::Literal,
        read: &dyn Fn(&mut Self) -> h::Expr,
    ) -> Vec<(String, h::ValueType, h::Expr)> {
        let argument = read(self);
        let fallback = self.expr_of(origin, h::ExprKind::Literal(absent));
        let value = self.expr_of(
            origin,
            h::ExprKind::Logical {
                operator: h::LogicalOperator::Coalesce,
                left: Box::new(argument),
                right: Box::new(fallback),
            },
        );
        let argument = read(self);
        let undefined = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Undefined));
        let present = self.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(argument),
                right: Box::new(undefined),
            },
        );
        vec![
            (name.to_owned(), ty, value),
            (
                format!("{name}{}", catalog::PRESENCE_SUFFIX),
                h::ValueType::plain(h::ScalarKind::Boolean),
                present,
            ),
        ]
    }

    /// Whether a type id is the class's own or one of a class that extends it: the id begins with
    /// the class's prefix, or lists it after a `|` among the prefixes of its ancestors. `first`
    /// and `second` are two reads of the same id.
    fn is_instance(
        &mut self,
        origin: h::Origin,
        prefix: &str,
        first: h::Expr,
        second: h::Expr,
    ) -> h::Expr {
        let own = self.string_literal(origin, prefix);
        let starts = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::StringSearch(h::StringSearch::StartsWith)),
                receiver: Some(Box::new(first)),
                arguments: vec![own],
            },
        );
        let inherited = self.string_literal(origin, &format!("|{prefix}"));
        let lists = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::StringSearch(h::StringSearch::Includes)),
                receiver: Some(Box::new(second)),
                arguments: vec![inherited],
            },
        );
        self.expr_of(
            origin,
            h::ExprKind::Logical {
                operator: h::LogicalOperator::Or,
                left: Box::new(starts),
                right: Box::new(lists),
            },
        )
    }

    pub(in crate::frontend) fn expr_of(&mut self, origin: h::Origin, kind: h::ExprKind) -> h::Expr {
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        h::Expr { id, origin, kind }
    }

    pub(in crate::frontend) fn statement_of(
        &mut self,
        origin: h::Origin,
        kind: h::StmtKind,
    ) -> h::Stmt {
        let id = h::StmtId(self.next_stmt);
        self.next_stmt += 1;
        h::Stmt { id, origin, kind }
    }

    pub(super) fn string_literal(&mut self, origin: h::Origin, text: &str) -> h::Expr {
        self.expr_of(
            origin,
            h::ExprKind::Literal(h::Literal::String(text.to_owned())),
        )
    }

    /// The one variable `name` of a callee that holds a `ty`, as the wire decoder reads it.
    pub(super) fn read_variable(
        &mut self,
        origin: h::Origin,
        read: &dyn Fn(&mut Self, &str, h::ValueType) -> h::Expr,
        name: &str,
        ty: h::ValueType,
    ) -> Result<h::Expr> {
        let Some((wire, initializer, coalesce)) = catalog::carried(ty) else {
            return Ok(read(self, name, ty));
        };
        let carrier = catalog::ParameterCarrier::One(wire, initializer, coalesce);
        assembly::read_returned_value(
            self,
            origin,
            read,
            name,
            &record_arguments::Layout::Value(carrier),
            (&mut Vec::new(), &mut Vec::new()),
        )
        .map(|(value, _)| value)
    }

    /// The statements that write each of the callee's result `variables` as one never written, so
    /// that a callee that does not run cannot answer with an earlier call's result.
    pub(super) fn clear_variables(
        &mut self,
        target: &h::Binding,
        origin: h::Origin,
        mut variables: Vec<(String, h::ValueType)>,
    ) -> Vec<h::Stmt> {
        let mut seen = std::collections::BTreeSet::new();
        variables.retain(|(name, _)| seen.insert(name.clone()));
        let string = h::ValueType::plain(h::ScalarKind::String);
        variables
            .into_iter()
            .map(|(name, ty)| {
                let name = self.string_literal(origin, &name);
                let value = self.unwritten(origin, ty);
                // Why nullable: only a parameter that accepts null takes a null string.
                let string_variable = Some(h::PayloadKind::Scalar(h::ScalarKind::String));
                let ty = h::ValueType {
                    null: ty.null || ty.payload == string_variable,
                    ..ty
                };
                let write =
                    self.argument_write_call(target, origin, vec![string, ty], vec![name, value]);
                self.statement_of(origin, h::StmtKind::Eval(write))
            })
            .collect()
    }

    /// What a variable of `ty` holds in a program that never wrote it: the zero of a value, and
    /// null otherwise.
    fn unwritten(&mut self, origin: h::Origin, ty: h::ValueType) -> h::Expr {
        let value = match ty.payload {
            // A string's variable is null, not the empty string that a read of it answers. Why not
            // `Unset`: the cell of a string starts as the empty one.
            Some(h::PayloadKind::Scalar(h::ScalarKind::String)) => {
                Some(h::ExprKind::Literal(h::Literal::Null))
            }
            Some(h::PayloadKind::Scalar(_)) if !ty.nullable() => {
                let span = oxc_span::Span::new(origin.start, origin.end);
                self.absent_value(ty, span, &mut Vec::new(), &mut 1)
            }
            Some(_) | None => None,
        };
        // Why not `Null`: it has no cell of the variable's kind to write from.
        let null = ty.payload.map_or(h::Literal::Null, h::Literal::Unset);
        self.expr_of(origin, value.unwrap_or(h::ExprKind::Literal(null)))
    }

    /// A member of the event receiver interface, which every behaviour handle implements.
    #[allow(clippy::too_many_arguments)]
    fn event_receiver_call(
        &mut self,
        receiver: &h::Binding,
        origin: h::Origin,
        _name: &str,
        signature: &str,
        arguments: Vec<h::ValueType>,
        result: Option<h::ValueType>,
        values: Vec<h::Expr>,
    ) -> h::Expr {
        let target = self.expr_of(origin, h::ExprKind::Local(receiver.id));
        self.event_receiver_call_on(target, origin, signature, arguments, result, values)
    }

    /// The same on a receiver that is any expression.
    pub(in crate::frontend) fn event_receiver_call_on(
        &mut self,
        target: h::Expr,
        origin: h::Origin,
        signature: &str,
        arguments: Vec<h::ValueType>,
        result: Option<h::ValueType>,
        values: Vec<h::Expr>,
    ) -> h::Expr {
        let access = receiver_access(signature, arguments, result, values.len());
        let runs_no_program_code = typeudon_externs::host_effects::runs_no_program_code(&access);
        self.receiver_member_call(target, origin, access, runs_no_program_code, values)
    }

    /// The write of an argument variable of a method of a TypeScript behaviour, before the event
    /// that reads it. Why not a catalog row: `SetProgramVariable` runs the change callback of a
    /// variable that has one, which a hand-written program may; a variable this compiler names
    /// for an argument has none.
    fn argument_write_call(
        &mut self,
        receiver: &h::Binding,
        origin: h::Origin,
        arguments: Vec<h::ValueType>,
        values: Vec<h::Expr>,
    ) -> h::Expr {
        let target = self.expr_of(origin, h::ExprKind::Local(receiver.id));
        let access = receiver_access(SET_VARIABLE, arguments, None, values.len());
        self.receiver_member_call(target, origin, access, true, values)
    }

    fn receiver_member_call(
        &mut self,
        target: h::Expr,
        origin: h::Origin,
        access: ExternalAccess,
        runs_no_program_code: bool,
        values: Vec<h::Expr>,
    ) -> h::Expr {
        let member = ExternalMember {
            receiver: check::behaviour_handle_type(),
            is_static: false,
            access,
            runs_no_program_code,
        }
        .intern();
        self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Native(NativeMember::External(member))),
                receiver: Some(Box::new(target)),
                arguments: values,
            },
        )
    }
}

impl Builder<'_> {
    /// `gameObject.GetComponent<T>()` for a behaviour class `T`: a call of the function that scans
    /// the object's behaviours for the first whose type id is `T`'s.
    pub(super) fn behaviour_lookup(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        fact: &check::BehaviourLookup,
        chain: bool,
    ) -> Result<h::ExprKind> {
        // `call` refuses an optional call before it looks for a behaviour lookup.
        debug_assert!(!call.optional);
        typeudon_hir::ensure_supported!(
            !chain && !member.optional && call.arguments.is_empty(),
            "a lookup of a behaviour is a call of GetComponent<T>() with no arguments outside an optional chain"
        );
        let Some(class) = fact.class else {
            typeudon_hir::bail_unsupported!(
                "GetComponent<T> looks up a behaviour only when T is a project behaviour class"
            );
        };
        let Some((_, prefix)) = self
            .type_id_prefixes
            .iter()
            .find(|(candidate, _)| candidate.as_str() == class)
        else {
            typeudon_hir::bail_unsupported!(
                "{class} is declared in a project without a package name, so a lookup cannot recognise it"
            );
        };
        typeudon_hir::ensure_supported!(
            prefix.kind != TypeIdKind::HandWritten,
            "{class} is a hand-written UdonSharp behaviour, which exports no type id for GetComponent<T> to recognise it by"
        );
        let prefix = prefix.clone();
        let source = self.expr(&member.object)?;
        let function = self.behaviour_lookup_function(class, &prefix)?;
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: vec![source],
        })
    }

    fn behaviour_lookup_function(
        &mut self,
        class: &str,
        prefix: &TypeIdPrefix,
    ) -> Result<h::FunctionId> {
        let key = (class.to_owned(), String::new());
        if let Some(existing) = self.behaviour_calls.get(&key) {
            return Ok(existing.function.id);
        }
        let id = self.reserve_deferred_callable()?;
        let origin = h::Origin {
            start: id.0,
            end: id.0,
        };
        let behaviour = h::ValueType::native(NativeKind::External(ExternalType(
            self.checked.behaviour_class(class),
        )));
        let nullable_behaviour = h::ValueType {
            null: true,
            ..behaviour
        };
        let game_object = h::ValueType::native(NativeKind::External(check::game_object_type()));
        let array = h::ValueType::native(NativeKind::External(check::behaviour_array_type()));
        let udon_int = h::ValueType::plain(h::ScalarKind::UdonInt);
        let string = h::ValueType::plain(h::ScalarKind::String);
        let nullable_string = h::ValueType {
            null: true,
            ..string
        };
        let source = self.binding("source", game_object, false);
        let behaviours = self.binding("behaviours", array, false);
        let index = self.binding("index", h::ValueType::plain(h::ScalarKind::Number), true);
        let candidate = self.binding("candidate", nullable_behaviour, false);
        let listed = self.binding("listed", nullable_string, false);
        let system_type = h::ValueType {
            null: true,
            ..h::ValueType::native(NativeKind::External(check::system_type()))
        };
        let kind = self.binding("kind", system_type, false);
        let answer = self.binding("answer", nullable_behaviour, true);

        let [get_components, length, get] =
            behaviour_lookup_externs(array, udon_int, nullable_behaviour);

        // const behaviours = source.GetComponents(UdonBehaviour);
        let receiver = self.expr_of(origin, h::ExprKind::Local(source.id));
        let all = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Native(NativeMember::External(
                    get_components,
                ))),
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
        );
        let declare_all = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: behaviours.clone(),
                initializer: all,
            }]),
        );
        // let index = 0;
        let zero = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Number(0.0)));
        let declare_index = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: index.clone(),
                initializer: zero,
            }]),
        );
        // while (index < behaviours.Length) { ... }
        let counter = self.expr_of(origin, h::ExprKind::Local(index.id));
        let all_length = self.expr_of(origin, h::ExprKind::Local(behaviours.id));
        let count = self.expr_of(
            origin,
            h::ExprKind::Get {
                target: h::FieldTarget::Native(NativeMember::External(length)),
                receiver: Some(Box::new(all_length)),
            },
        );
        let in_range = self.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(counter),
                right: Box::new(count),
            },
        );
        // const candidate = behaviours.Get(index);
        let list = self.expr_of(origin, h::ExprKind::Local(behaviours.id));
        let position = self.expr_of(origin, h::ExprKind::Local(index.id));
        let at = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::UdonConvert(h::UdonConverter::ToUdonInt)),
                receiver: None,
                arguments: vec![position],
            },
        );
        let element = self.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Native(NativeMember::External(get))),
                receiver: Some(Box::new(list)),
                arguments: vec![at],
            },
        );
        let declare_candidate = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: candidate.clone(),
                initializer: element,
            }]),
        );

        // const kind = candidate.GetProgramVariableType("__typeudon_type_id");
        // A behaviour of another program has no such variable. Asking for its type is how UdonSharp
        // tests for a type (MIT); no supported contract guarantees that a missing variable returns null,
        // so a `try` never admits this call as native-fault-free.
        let probe_handle = self.expr_of(origin, h::ExprKind::Local(candidate.id));
        let probe_name = self.string_literal(origin, TYPE_ID);
        let probe = self.event_receiver_call_on(
            probe_handle,
            origin,
            "__GetProgramVariableType__SystemString__SystemType",
            vec![string],
            Some(system_type),
            vec![probe_name],
        );
        let declare_kind = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: kind.clone(),
                initializer: probe,
            }]),
        );
        let kind_value = self.expr_of(origin, h::ExprKind::Local(kind.id));
        let kind_null = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
        let has_variable = self.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(kind_value),
                right: Box::new(kind_null),
            },
        );
        // const listed = candidate.GetProgramVariable("__typeudon_type_id");
        let handle = self.expr_of(origin, h::ExprKind::Local(candidate.id));
        let variable = self.string_literal(origin, TYPE_ID);
        let listed_id = self.event_receiver_call_on(
            handle,
            origin,
            GET_VARIABLE,
            vec![string],
            Some(nullable_string),
            vec![variable],
        );
        let declare_listed = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: listed.clone(),
                initializer: listed_id,
            }]),
        );
        // if (listed !== null && listed.startsWith(prefix)) return candidate;
        let present_value = self.expr_of(origin, h::ExprKind::Local(listed.id));
        let null = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
        let present = self.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(present_value),
                right: Box::new(null),
            },
        );
        let first = self.expr_of(origin, h::ExprKind::Local(listed.id));
        let second = self.expr_of(origin, h::ExprKind::Local(listed.id));
        let starts = self.is_instance(origin, &prefix.text(), first, second);
        let matches = self.expr_of(
            origin,
            h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(present),
                right: Box::new(starts),
            },
        );
        let found_value = self.expr_of(origin, h::ExprKind::Local(candidate.id));
        let keep = self.expr_of(
            origin,
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Local(answer.id),
                value: Box::new(found_value),
            },
        );
        let keep = self.statement_of(origin, h::StmtKind::Eval(keep));
        let leave = self.statement_of(origin, h::StmtKind::Break);
        let found = self.statement_of(
            origin,
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: vec![keep, leave],
            }),
        );
        let check = self.statement_of(
            origin,
            h::StmtKind::If {
                test: matches,
                yes: Box::new(found),
                no: None,
            },
        );
        // if (kind !== null) { const listed = ...; if (matches) { answer = candidate; break; } }
        let guarded = self.statement_of(
            origin,
            h::StmtKind::Block(h::Block {
                bindings: vec![listed.clone()],
                statements: vec![declare_listed, check],
            }),
        );
        let guard = self.statement_of(
            origin,
            h::StmtKind::If {
                test: has_variable,
                yes: Box::new(guarded),
                no: None,
            },
        );
        // index++;
        let step = self.expr_of(
            origin,
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(index.id),
                prefix: false,
            },
        );
        let advance = self.statement_of(origin, h::StmtKind::Eval(step));
        let body = h::Block {
            bindings: vec![candidate.clone(), kind.clone()],
            statements: vec![declare_candidate, declare_kind, guard, advance],
        };
        let body = self.statement_of(origin, h::StmtKind::Block(body));
        let scan = self.statement_of(
            origin,
            h::StmtKind::While {
                test: in_range,
                body: Box::new(body),
            },
        );
        let answered = self.expr_of(origin, h::ExprKind::Local(answer.id));
        let absent = self.statement_of(origin, h::StmtKind::Return(Some(answered)));
        let nothing = self.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
        let declare_answer = self.statement_of(
            origin,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: answer.clone(),
                initializer: nothing,
            }]),
        );
        let function = h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters: vec![h::Parameter {
                binding: source.id,
                name: source.name.clone(),
                ty: game_object,
                initialization: h::ParameterInit::Required,
                stable_reference: false,
            }],
            return_kind: h::ReturnKind::Value(nullable_behaviour),
            body: h::Block {
                bindings: vec![behaviours, index, answer],
                statements: vec![declare_all, declare_index, declare_answer, scan, absent],
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls
            .insert(key, BehaviourCallFunction { function });
        Ok(id)
    }
}

/// The externs `behaviour_lookup_function` calls: `GetComponents`, the array's `Length` and `Get`.
fn behaviour_lookup_externs(
    array: h::ValueType,
    udon_int: h::ValueType,
    nullable_behaviour: h::ValueType,
) -> [&'static ExternalMember; 3] {
    let get_components = ExternalMember {
        receiver: check::game_object_type(),
        is_static: false,
        access: ExternalAccess::Method {
            signature:
                "UnityEngineGameObject.__GetComponents__SystemType__UnityEngineComponentArray"
                    .to_owned(),
            arguments: Vec::new(),
            result: Some(array),
            type_argument: Some((0, "VRC.Udon.UdonBehaviour", true)),
            component_result: false,
            result_by_reference: None,
            enums: Vec::new(),
            optional_enums: 0,
        },
        runs_no_program_code: false,
    }
    .intern();
    let length = ExternalMember {
        receiver: check::behaviour_array_type(),
        is_static: false,
        access: ExternalAccess::Property {
            getter: "UnityEngineComponentArray.__get_Length__SystemInt32".to_owned(),
            setter: None,
            value: udon_int,
            host_enum: None,
        },
        runs_no_program_code: false,
    }
    .intern();
    let get = ExternalMember {
        receiver: check::behaviour_array_type(),
        is_static: false,
        access: ExternalAccess::Method {
            signature: "UnityEngineComponentArray.__Get__SystemInt32__UnityEngineComponent"
                .to_owned(),
            arguments: vec![udon_int],
            result: Some(nullable_behaviour),
            type_argument: None,
            component_result: true,
            result_by_reference: None,
            enums: vec![None],
            optional_enums: 0,
        },
        runs_no_program_code: false,
    }
    .intern();
    [get_components, length, get]
}

/// A string result whose null test is supported: a string slot that was copied from a
/// variable the callee never wrote is null and answers the comparison without a fault.
fn guarded_string(ty: h::ValueType) -> bool {
    !ty.nullable()
        && !ty.undefined
        && matches!(
            ty.payload,
            Some(h::PayloadKind::Scalar(h::ScalarKind::String))
        )
}

/// A column array a rows loop fills, named by the variable it is written to.
struct Column {
    variable: String,
    kind: h::NativeArrayKind,
    local: h::Binding,
}
/// The arrays of one array leaf, joined end to end in a local that the loop extends.
struct Joined {
    variable: String,
    carried: catalog::CarriedArray,
    flat: h::Binding,
}
