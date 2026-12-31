//! Host-only async entry adapter. Source calls still use the original async function.
use super::*;

const ACCEPTED: &str = "__typeudon_async_accepted";
const STATUS: &str = "__typeudon_async_status";
const CALLBACK: &str = "__typeudon_async_callback";
const FULFILLED: &str = "__typeudon_async_fulfilled";
const REJECTED: &str = "__typeudon_async_rejected";
pub(super) const NOTIFY: &str = "__typeudon_async_notify";

#[derive(Clone, Copy)]
pub(super) struct AsyncRootFields {
    accepted: h::FieldId,
    status: h::FieldId,
    callback: h::FieldId,
    fulfilled: h::FieldId,
    rejected: h::FieldId,
    busy: h::FieldId,
    pending: h::FieldId,
    outcome: h::FieldId,
    active_callback: h::FieldId,
    active_fulfilled: h::FieldId,
    active_rejected: h::FieldId,
}

pub(super) fn async_root_fields(fields: &mut Vec<h::Field>) -> Result<AsyncRootFields> {
    let mut add = |name: Option<&str>, ty, initializer| {
        let id = h::FieldId(u32::MAX - fields.len() as u32);
        fields.push(h::Field {
            identity: id,
            serialized_name: name.map(str::to_owned),
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: None,
            ty,
            initializer,
            mutable: true,
        });
        id
    };
    let boolean = h::ValueType::plain(h::ScalarKind::Boolean);
    let int = h::ValueType::plain(h::ScalarKind::UdonInt);
    let target = h::ValueType {
        null: true,
        ..h::ValueType::native(h::NativeKind::External(check::behaviour_handle_type()))
    };
    let string = h::ValueType {
        null: true,
        ..h::ValueType::plain(h::ScalarKind::String)
    };
    let false_value = || h::FieldInitializer::ScalarLiteral(h::ScalarKind::Boolean, "false".into());
    let zero = h::FieldInitializer::ScalarLiteral(h::ScalarKind::UdonInt, "0".into());
    Ok(AsyncRootFields {
        accepted: add(Some(ACCEPTED), boolean, false_value()),
        status: add(Some(STATUS), int, zero),
        callback: add(Some(CALLBACK), target, h::FieldInitializer::Null),
        fulfilled: add(Some(FULFILLED), string, h::FieldInitializer::Null),
        rejected: add(Some(REJECTED), string, h::FieldInitializer::Null),
        busy: add(None, boolean, false_value()),
        pending: add(None, boolean, false_value()),
        outcome: add(
            None,
            int,
            h::FieldInitializer::ScalarLiteral(h::ScalarKind::UdonInt, "0".into()),
        ),
        active_callback: add(None, target, h::FieldInitializer::Null),
        active_fulfilled: add(None, string, h::FieldInitializer::Null),
        active_rejected: add(None, string, h::FieldInitializer::Null),
    })
}

fn read(b: &mut Builder<'_>, origin: h::Origin, field: h::FieldId) -> h::Expr {
    b.expr_of(
        origin,
        h::ExprKind::Get {
            target: h::FieldTarget::Behavior(field),
            receiver: None,
        },
    )
}

fn write(b: &mut Builder<'_>, origin: h::Origin, field: h::FieldId, value: h::Expr) -> h::Stmt {
    let assign = b.expr_of(
        origin,
        h::ExprKind::Assign {
            operator: h::AssignmentOperator::Assign,
            target: h::Place::Field {
                target: h::FieldTarget::Behavior(field),
                receiver: None,
            },
            value: Box::new(value),
        },
    );
    b.statement_of(origin, h::StmtKind::Eval(assign))
}

fn literal(
    b: &mut Builder<'_>,
    origin: h::Origin,
    field: h::FieldId,
    value: h::Literal,
) -> h::Stmt {
    let value = b.expr_of(origin, h::ExprKind::Literal(value));
    write(b, origin, field, value)
}

fn copy(b: &mut Builder<'_>, origin: h::Origin, to: h::FieldId, from: h::FieldId) -> h::Stmt {
    let value = read(b, origin, from);
    write(b, origin, to, value)
}

/// Whether the completion callback has both a behaviour to receive it and an event to send.
fn callback_named(
    b: &mut Builder<'_>,
    origin: h::Origin,
    target: h::Expr,
    event: h::Expr,
) -> h::Expr {
    let mut present = |value| {
        let null = b.expr_of(origin, h::ExprKind::Literal(h::Literal::Null));
        b.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(value),
                right: Box::new(null),
            },
        )
    };
    let has_target = present(target);
    let has_name = present(event);
    b.expr_of(
        origin,
        h::ExprKind::Logical {
            operator: h::LogicalOperator::And,
            left: Box::new(has_target),
            right: Box::new(has_name),
        },
    )
}

impl AsyncRootFields {
    /// Rethrows a rejection that no callback is told of, so that the derived Promise, which
    /// nothing handles, reports it as any other unhandled rejection.
    fn rethrow_unheard(
        self,
        b: &mut Builder<'_>,
        origin: h::Origin,
        reason: h::BindingId,
    ) -> h::Stmt {
        let target = read(b, origin, self.active_callback);
        let event = read(b, origin, self.active_rejected);
        let heard = callback_named(b, origin, target, event);
        let unheard = b.expr_of(
            origin,
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(heard),
            },
        );
        let reason = b.expr_of(origin, h::ExprKind::Local(reason));
        let throw = b.statement_of(origin, h::StmtKind::Throw(reason));
        b.statement_of(
            origin,
            h::StmtKind::If {
                test: unheard,
                yes: Box::new(throw),
                no: None,
            },
        )
    }

    pub(super) fn begin(self, b: &mut Builder<'_>, origin: h::Origin) -> Vec<h::Stmt> {
        let test = read(b, origin, self.busy);
        let early = b.statement_of(origin, h::StmtKind::Return(None));
        let reject = b.statement_of(
            origin,
            h::StmtKind::If {
                test,
                yes: Box::new(early),
                no: None,
            },
        );
        vec![
            literal(b, origin, self.accepted, h::Literal::Boolean(false)),
            reject,
            copy(b, origin, self.active_callback, self.callback),
            copy(b, origin, self.active_fulfilled, self.fulfilled),
            copy(b, origin, self.active_rejected, self.rejected),
            literal(b, origin, self.busy, h::Literal::Boolean(true)),
            literal(b, origin, self.status, h::Literal::Int32(1)),
            literal(b, origin, self.accepted, h::Literal::Boolean(true)),
        ]
    }

    pub(super) fn handler(
        self,
        b: &mut Builder<'_>,
        origin: h::Origin,
        rejected: bool,
    ) -> h::PromiseHandler {
        // Run the notification in a separate host entry, not while the Promise dispatcher
        // owns its scratch cells. Delayed events on another behaviour are not part of the
        // supported host contract. Keep the guard until this notification runs.
        let member = h::ExternalMember {
            receiver: check::behaviour_handle_type(),
            is_static: false,
            access: h::ExternalAccess::Method {
                signature: "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEventDelayedFrames__SystemString_SystemInt32_VRCUdonCommonEnumsEventTiming__SystemVoid".into(),
                arguments: vec![
                    h::ValueType::plain(h::ScalarKind::String),
                    h::ValueType::plain(h::ScalarKind::UdonInt),
                    h::ValueType::plain(h::ScalarKind::Number),
                ],
                result: None,
                type_argument: None,
                component_result: false,
                result_by_reference: None,
                enums: vec![None, None, Some(h::HostEnum {
                    udon: "VRCUdonCommonEnumsEventTiming", values: vec![0],
                })],
                optional_enums: 0,
            },
            runs_no_program_code: false,
        }.intern();
        let target = b.own_handle(origin);
        let name = b.expr_of(
            origin,
            h::ExprKind::Literal(h::Literal::String(NOTIFY.into())),
        );
        let one = b.expr_of(origin, h::ExprKind::Literal(h::Literal::Int32(1)));
        let timing = b.expr_of(origin, h::ExprKind::Literal(h::Literal::Number(0.0)));
        let schedule = b.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Native(h::NativeMember::External(member))),
                receiver: Some(Box::new(target)),
                arguments: vec![name, one, timing],
            },
        );
        let mut statements = vec![
            literal(
                b,
                origin,
                self.outcome,
                h::Literal::Int32(if rejected { 3 } else { 2 }),
            ),
            literal(b, origin, self.pending, h::Literal::Boolean(true)),
            b.statement_of(origin, h::StmtKind::Eval(schedule)),
        ];
        let mut parameters = Vec::new();
        if rejected {
            let reason = b.binding("asyncReason", h::ValueType::UNKNOWN, true);
            statements.push(self.rethrow_unheard(b, origin, reason.id));
            parameters.push(reason);
        }
        h::PromiseHandler {
            parameters,
            captures: vec![],
            snapshots: Vec::new(),
            captures_caught: vec![],
            captures_this: false,
            thenable_free_source: false,
            return_kind: h::ReturnKind::Void,
            asynchronous: None,
            body: h::PromiseHandlerBody::Block(h::Block {
                bindings: vec![],
                statements,
            }),
        }
    }

    pub(super) fn notification(self, b: &mut Builder<'_>, id: h::FunctionId) -> h::Function {
        let origin = h::Origin { start: 0, end: 0 };
        let pending = read(b, origin, self.pending);
        let not_pending = b.expr_of(
            origin,
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(pending),
            },
        );
        let early = b.statement_of(origin, h::StmtKind::Return(None));
        let guard = b.statement_of(
            origin,
            h::StmtKind::If {
                test: not_pending,
                yes: Box::new(early),
                no: None,
            },
        );
        let target = b.binding(
            "asyncCallback",
            h::ValueType {
                null: true,
                ..h::ValueType::native(h::NativeKind::External(check::behaviour_handle_type()))
            },
            false,
        );
        let event = b.binding(
            "asyncEvent",
            h::ValueType {
                null: true,
                ..h::ValueType::plain(h::ScalarKind::String)
            },
            false,
        );
        let outcome = read(b, origin, self.outcome);
        let error = b.expr_of(origin, h::ExprKind::Literal(h::Literal::Int32(3)));
        let rejected = b.expr_of(
            origin,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictEquality,
                left: Box::new(outcome),
                right: Box::new(error),
            },
        );
        let error = read(b, origin, self.active_rejected);
        let success = read(b, origin, self.active_fulfilled);
        let chosen = b.expr_of(
            origin,
            h::ExprKind::Conditional {
                test: Box::new(rejected),
                yes: Box::new(error),
                no: Box::new(success),
            },
        );
        let callback = read(b, origin, self.active_callback);
        let snapshot = b.statement_of(
            origin,
            h::StmtKind::Declare(vec![
                h::Declaration {
                    binding: target.clone(),
                    initializer: callback,
                },
                h::Declaration {
                    binding: event.clone(),
                    initializer: chosen,
                },
            ]),
        );
        let target_ref = b.expr_of(origin, h::ExprKind::Local(target.id));
        let event_ref = b.expr_of(origin, h::ExprKind::Local(event.id));
        let has_both = callback_named(b, origin, target_ref, event_ref);
        let member = h::ExternalMember {
            receiver: check::behaviour_handle_type(),
            is_static: false,
            access: h::ExternalAccess::Method {
                signature: "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEvent__SystemString__SystemVoid".into(),
                arguments: vec![h::ValueType::plain(h::ScalarKind::String)],
                result: None,
                type_argument: None,
                component_result: false,
                result_by_reference: None,
                enums: vec![None],
                optional_enums: 0,
            },
            runs_no_program_code: false,
        }.intern();
        let target_ref = b.expr_of(origin, h::ExprKind::Local(target.id));
        let event_ref = b.expr_of(origin, h::ExprKind::Local(event.id));
        let empty = b.expr_of(
            origin,
            h::ExprKind::Literal(h::Literal::String(String::new())),
        );
        let name = b.expr_of(
            origin,
            h::ExprKind::Logical {
                operator: h::LogicalOperator::Coalesce,
                left: Box::new(event_ref),
                right: Box::new(empty),
            },
        );
        let call = b.expr_of(
            origin,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Native(h::NativeMember::External(member))),
                receiver: Some(Box::new(target_ref)),
                arguments: vec![name],
            },
        );
        let send = b.statement_of(origin, h::StmtKind::Eval(call));
        let notify = b.statement_of(
            origin,
            h::StmtKind::If {
                test: has_both,
                yes: Box::new(send),
                no: None,
            },
        );
        h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::InstanceMethod,
            parameters: vec![],
            return_kind: h::ReturnKind::Void,
            object_shape: None,
            object_fields: None,
            default_locals: vec![],
            never: false,
            body: h::Block {
                bindings: vec![target, event],
                statements: vec![
                    guard,
                    snapshot,
                    literal(b, origin, self.active_callback, h::Literal::Null),
                    literal(b, origin, self.active_fulfilled, h::Literal::Null),
                    literal(b, origin, self.active_rejected, h::Literal::Null),
                    literal(b, origin, self.pending, h::Literal::Boolean(false)),
                    copy(b, origin, self.status, self.outcome),
                    literal(b, origin, self.busy, h::Literal::Boolean(false)),
                    // Nothing belonging to the completed invocation is written after the callback.
                    notify,
                ],
            },
        }
    }
}
