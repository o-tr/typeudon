//! Direct self-sends and scheduled calls to exported events.
use super::*;
use oxc_ast_visit::{Visit, walk};

impl Builder<'_> {
    pub(super) fn is_send_custom_event(&self, host: h::HostCall) -> bool {
        matches!(host, h::HostCall::Native(h::NativeMember::External(member))
            if crate::check::is_send_custom_event(member))
    }

    /// A synchronous self-send cannot go through the host: re-entry would overwrite
    /// the running frames. Dispatch the saved argument to ordinary project calls.
    pub(in crate::frontend) fn event_dispatch(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::CallExpression(call) = expression.get_inner_expression() else {
            return Ok(None);
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return Ok(None);
        };
        let Some(names) = self
            .checked
            .host_calls
            .event_choices
            .get(&Site::of_oxc(member))
        else {
            return Ok(None);
        };
        let argument = self.event_argument(call, member)?;
        let targets = names
            .iter()
            .map(|name| {
                self.event_function("SendCustomEvent", name)
                    .map(|function| (h::Literal::String(name.clone()), function))
            })
            .collect::<Result<Vec<_>>>()?;
        let span = call.span;
        let key = self.binding(
            "#event_name",
            h::ValueType::plain(h::ScalarKind::String),
            false,
        );
        let value = self.expr(argument)?;
        let store = self.declare(&key, value, argument.span());
        let Some(dispatch) = self.by_key(
            &targets,
            span,
            |this| Ok(this.read(&key, span)),
            |this, function| {
                let call = this.synthetic(Self::event_call(function), span);
                Ok(this.synthetic_statement(h::StmtKind::Eval(call), span))
            },
            Self::branch_by_key,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(h::StmtKind::Block(h::Block {
            bindings: vec![key],
            statements: vec![store, dispatch],
        })))
    }

    fn event_argument<'a, 'b>(
        &self,
        call: &'a CallExpression<'b>,
        member: &StaticMemberExpression<'_>,
    ) -> Result<&'a Expression<'b>> {
        typeudon_hir::ensure_supported!(
            matches!(member.object, Expression::ThisExpression(_)),
            "SendCustomEvent is supported on this only"
        );
        let [argument] = call.arguments.as_slice() else {
            typeudon_hir::bail_unsupported!("SendCustomEvent takes the event name");
        };
        argument.as_expression().ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "SendCustomEvent on this requires a compile-time constant event name",
            )
        })
    }

    /// `this.SendCustomEvent("Name")` as the call it stands for in the project's own TypeScript.
    pub(super) fn send_custom_event(
        &mut self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
    ) -> Result<h::ExprKind> {
        let argument = self.event_argument(call, member)?;
        let Some(name) = constant_argument(self.checked, argument) else {
            typeudon_hir::bail_unsupported!(
                "SendCustomEvent on this requires a compile-time constant event name"
            );
        };
        self.event_function("SendCustomEvent", &name)
            .map(Self::event_call)
    }

    /// `this.SendCustomNetworkEvent(NetworkEventTarget.Self, "Name")` as the call it stands for. The
    /// host runs the event inside the call, as it does for `SendCustomEvent`, so the extern would
    /// re-enter the program over the frames of the running methods. A name the host would not
    /// raise (a leading underscore) is refused; it needs no exported label, since no host call is made.
    pub(super) fn network_event_to_self(
        &self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        position: usize,
    ) -> Result<Option<h::ExprKind>> {
        if !targets_self(call) {
            return Ok(None);
        }
        self.check_network_sync_mode()?;
        typeudon_hir::ensure_supported!(
            matches!(member.object, Expression::ThisExpression(_)),
            "scheduled events are supported on this only"
        );
        let name = call
            .arguments
            .get(position)
            .and_then(|argument| constant_argument(self.checked, argument.as_expression()?))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "a scheduled event on this requires a compile-time constant event name",
                )
            })?;
        typeudon_hir::ensure_supported!(
            !name.starts_with('_'),
            "a scheduled event names {name:?}, which the host never raises for a network event because its name has a leading underscore"
        );
        self.event_function("SendCustomNetworkEvent", &name)
            .map(Self::event_call)
            .map(Some)
    }

    fn check_network_sync_mode(&self) -> Result<()> {
        // Admit only explicit Manual or Continuous synchronization; other modes are not supported.
        typeudon_hir::ensure_supported!(
            matches!(
                self.behaviour_sync_mode,
                Some(h::BehaviourSyncMode::Manual | h::BehaviourSyncMode::Continuous)
            ),
            "SendCustomNetworkEvent is not supported unless the behaviour declares syncMode \"Manual\" or \"Continuous\": a network event sent from a behaviour with sync mode None is not delivered, and the mode a decorator that states none gets is not defined"
        );
        Ok(())
    }

    fn event_function(&self, sender: &str, name: &str) -> Result<h::FunctionId> {
        let Some(target) = self.event_targets.get(name) else {
            typeudon_hir::bail_unsupported!(
                "{sender} names {name:?}, which is no method of this class that takes no arguments and returns nothing"
            );
        };
        Ok(target.function)
    }

    fn event_call(function: h::FunctionId) -> h::ExprKind {
        h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::InstanceMethod,
                shape: None,
            },
            receiver: None,
            arguments: Vec::new(),
        }
    }
}

/// The string the checker recorded for a constant call argument.
fn constant_argument(checked: &check::CheckedSource, argument: &Expression<'_>) -> Option<String> {
    checked
        .literal_keys
        .constant_strings
        .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(
            argument,
        ))
        .cloned()
}

/// The position of the event name among the arguments of a call to one of the externs that raise a
/// named event later or on another machine, and whether it is a network event; `None` for any
/// other call.
pub fn scheduled_event_name_position(host: h::HostCall) -> Option<(usize, bool)> {
    let h::HostCall::Native(h::NativeMember::External(member)) = host else {
        return None;
    };
    if !crate::check::is_behaviour_handle(member.receiver) {
        return None;
    }
    let (position, delay) = member.scheduled_event()?;
    Some((position, delay == h::EventDelay::None))
}

/// The constant names that the class's own `this.SendCustomEventDelayed*` and
/// `this.SendCustomNetworkEvent` calls raise. The catalog fixes the exported labels, and the type
/// id built from them, before any body is lowered, so a method that is only exported because a
/// call names it has to be found by this scan, which identifies the calls by the checker's
/// binding of the member and never by spelling.
pub fn scheduled_event_names(class: &Class<'_>, checked: &check::CheckedSource) -> HashSet<String> {
    struct Names<'s> {
        checked: &'s check::CheckedSource,
        found: HashSet<String>,
    }
    impl<'a> Visit<'a> for Names<'_> {
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            if let Expression::StaticMemberExpression(member) = &call.callee
                && matches!(member.object, Expression::ThisExpression(_))
                && let Some(native) = self
                    .checked
                    .host_calls
                    .native_calls
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                && let Some((position, networked)) =
                    scheduled_event_name_position(h::HostCall::Native(*native))
                && !(networked && targets_self(call))
                && let Some(name) = call
                    .arguments
                    .get(position)
                    .and_then(|argument| constant_argument(self.checked, argument.as_expression()?))
            {
                self.found.insert(name);
            }
            walk::walk_call_expression(self, call);
        }
    }
    let mut names = Names {
        checked,
        found: HashSet::default(),
    };
    names.visit_class(class);
    names.found
}

/// The value of `NetworkEventTarget.Others`, a supported target that excludes the sending machine.
const NETWORK_TARGET_OTHERS: f64 = 2.0;

/// The value of `NetworkEventTarget.Self`, which names the sending machine.
const NETWORK_TARGET_SELF: f64 = 3.0;

/// Normalization has already replaced the enum member with its value.
fn targets_self(call: &CallExpression<'_>) -> bool {
    matches!(
        call.arguments.first().and_then(Argument::as_expression),
        Some(Expression::NumericLiteral(target)) if target.value == NETWORK_TARGET_SELF
    )
}

impl Builder<'_> {
    /// The host runs these later, by looking the name up among the program's exported labels; no record
    /// says what it does for a name that is not there, so the compiler requires one. Resolve the
    /// constant source method name to the exported label that the extern must receive.
    pub(super) fn scheduled_event_label(
        &self,
        call: &CallExpression<'_>,
        member: &StaticMemberExpression<'_>,
        position: usize,
        networked: bool,
    ) -> Result<String> {
        if networked {
            self.check_network_sync_mode()?;
        }
        if networked {
            // Normalization has already replaced the enum member with its value.
            let others = matches!(
                call.arguments.first().and_then(Argument::as_expression),
                Some(Expression::NumericLiteral(target)) if target.value == NETWORK_TARGET_OTHERS
            );
            // All and Owner can also run inside the call here; neither a
            // direct call nor the extern alone stands for that and the delivery to another client.
            typeudon_hir::ensure_supported!(
                others,
                "SendCustomNetworkEvent is supported for NetworkEventTarget.Others and NetworkEventTarget.Self only: All and Owner can run the event inside the call on the sending machine and also deliver it to another client, which is not lowered"
            );
        }
        typeudon_hir::ensure_supported!(
            matches!(member.object, Expression::ThisExpression(_)),
            "scheduled events are supported on this only"
        );
        let name = call
            .arguments
            .get(position)
            .and_then(|argument| constant_argument(self.checked, argument.as_expression()?))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "a scheduled event on this requires a compile-time constant event name",
                )
            })?;
        self.event_targets.get(&name).and_then(|target| target.label.clone()).ok_or_else(|| {
            typeudon_hir::Unsupported::reject(format!(
                "a scheduled event names {name:?}, which is not a method of this class that takes no arguments, returns nothing and has a name without a leading underscore"
            ))
        })
    }
}
