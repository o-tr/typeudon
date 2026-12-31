//! Registering a promise then-chain: the handler layout, environment and queue nodes.
use super::*;
use crate::async_await::require_settled;
use crate::promise_cell::PENDING_CELL;
use crate::refusals::{RuleId, reject};
use typeudon_externs::KnownExtern;
use typeudon_hir_passes::lift_promise_handlers::{ThenStep, then_plan};

/// The Promise a `then` or `catch` observes. `Promise.resolve(promise)` returns a native
/// Promise unchanged, so a direct call of a project async function stands for itself.
fn settled_receiver<'e>(program: &Program, promise: &'e Expr) -> &'e Expr {
    if let ExprKind::Call {
        target: CallTarget::Host(HostCall::PromiseResolve(_)),
        arguments,
        ..
    } = &promise.kind
        && let [argument] = arguments.as_slice()
        && hir::flow::direct_async_project_call(program, argument).is_some()
    {
        return argument;
    }
    promise
}

fn settled_scalar(ty: ValueType) -> bool {
    ty.payload
        .is_none_or(|payload| matches!(payload, PayloadKind::Scalar(_)))
}

macro_rules! refuse_then {
    ($rule:ident, $($message:tt)+) => {
        return Err(reject(RuleId::$rule, format_args!($($message)+)))
    };
}

impl Emitter<'_> {
    /// The captured values, those of the alternate and the chain's environment, stored in the
    /// handler's node.
    #[allow(clippy::too_many_arguments)]
    fn store_handler_environment(
        &mut self,
        node: SlotId,
        capture_offset: usize,
        captures: &[(BindingId, Value)],
        alternate: Option<(&PromiseHandler, &[(BindingId, Value)])>,
        chain: &[PreparedChain<'_>],
        alternate_extent: usize,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        for (index, (_, value)) in captures.iter().enumerate() {
            if let Some(slot) = value.payload {
                self.store_frame_slot(
                    indices,
                    node,
                    capture_payload_cell(capture_offset, index),
                    slot,
                )?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(
                    indices,
                    node,
                    capture_tag_cell(capture_offset, index),
                    slot,
                )?;
            }
        }
        if let Some((_, values)) = alternate {
            for (index, (_, value)) in values.iter().enumerate() {
                if let Some(slot) = value.payload {
                    self.store_frame_slot(
                        indices,
                        node,
                        capture_payload_cell(captures_end(capture_offset, captures.len()), index),
                        slot,
                    )?;
                }
                if let Some(slot) = value.tag {
                    self.store_frame_slot(
                        indices,
                        node,
                        capture_tag_cell(captures_end(capture_offset, captures.len()), index),
                        slot,
                    )?;
                }
            }
        }
        if !chain.is_empty() {
            self.store_chain_environment(
                node,
                captures_end(capture_offset, captures.len()) + alternate_extent,
                chain,
            )?;
        }
        Ok(())
    }

    /// The outcome of the awaited call (its failure, rejection packet and value) stored in the
    /// handler's node at the cells its handler and next stage read.
    pub(super) fn store_then_outcome(
        &mut self,
        outcome: ThenOutcome,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let ThenOutcome {
            node,
            status,
            has_status,
            has_alternate,
            failed,
            packet,
            value,
            stores_value,
        } = outcome;
        if let Some(failed) = failed {
            self.store_frame_slot(indices, node, status, failed)?;
        } else if has_status {
            let falsity = self.async_jobs.as_ref().unwrap().queue.falsity;
            self.store_frame_slot(indices, node, status, falsity)?;
        }
        if let Some(packet) = packet {
            self.store_frame_slot(
                indices,
                node,
                if has_alternate || has_status {
                    status + 1
                } else {
                    3
                },
                packet,
            )?;
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        if stores_value {
            if let Some(slot) = value.payload {
                self.store_frame_slot(indices, node, NODE_VALUE_PAYLOAD, slot)?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(indices, node, NODE_VALUE_TAG, slot)?;
            }
        }
        Ok(())
    }

    fn discard_suspending_then(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        callbacks: PromiseCallbacks<'_>,
    ) -> Result<()> {
        let PromiseCallbacks {
            handler,
            captures,
            rejection_only,
            delayed,
            alternate,
            chain,
            unhandled,
        } = callbacks;
        let CallTarget::Project { function, .. } = target else {
            unreachable!()
        };
        let parameter = handler.parameters.first().cloned();
        // A failure in the receiver or the arguments propagates to the caller, so they run before
        // the node becomes the current job; afterwards nothing would restore it.
        let receiver_value = self.call_receiver(target, receiver, arguments)?;
        let argument_values = self.arguments(arguments)?;
        // Why atomic: until `current` is restored, a yield of the caller would save it into the
        // node of the callee.
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let pending = jobs.pending;
        let waiting = jobs.waiting;
        let has_budget = jobs.budget.is_some();
        let capture_offset = handler_capture_offset(true, waiting.is_some(), has_budget);
        let handler_index = jobs.handlers.len();
        let alternate_extent = alternate.map_or(0, |(_, values)| 2 * values.len() + 2);
        let id =
            i32::try_from(handler_index).context("too many items for an Int32 count or index")?;
        let has_status = unhandled || chain_has_status(rejection_only, alternate.is_some(), chain);
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                chain_status: unhandled.then(|| captures_end(capture_offset, captures.len()) + 1),
                body: Some(handler.body.clone()),
                parameter: parameter.clone(),
                result: ValueType::UNDEFINED,
                captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                suspending: Some(function),
                rejection_only,
                alternate: alternate
                    .as_ref()
                    .map(|(handler, captures)| AlternateHandler {
                        delayed,
                        delayed_id: None,
                        body: handler.body.clone(),
                        parameter: handler.parameters.first().cloned(),
                        captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                    }),
                ..Default::default()
            });
        if !chain.is_empty() {
            self.register_fulfillment_chain(
                handler_index,
                handler,
                captures_end(capture_offset, captures.len()) + alternate_extent,
                rejection_only,
                alternate.is_some(),
                unhandled,
                chain,
            )?;
        }
        let size = self
            .int32_literal(
                i32::try_from(
                    captures_end(capture_offset, captures.len())
                        + alternate
                            .as_ref()
                            .map_or(0, |(_, values)| 2 * values.len() + 2)
                        + usize::from(!chain.is_empty() || unhandled)
                        + 2 * usize::from(has_status),
                )
                .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(queue, size, queue.node);
        let mut indices = HashMap::default();
        if has_budget {
            self.store_frame_slot(
                &mut indices,
                queue.node,
                JOB_AWAITED_AT_SUSPEND,
                queue.falsity,
            )?;
        }
        self.store_handler_environment(
            queue.node,
            capture_offset,
            captures,
            alternate,
            chain,
            alternate_extent,
            &mut indices,
        )?;
        let previous = self.object_slot();
        let previous_pending = self.temporary(ScalarKind::Boolean).slot;
        self.copy(current, previous);
        self.copy(pending, previous_pending);
        let previous_waiting = waiting.map(|slot| {
            let previous = self.temporary(ScalarKind::Boolean).slot;
            self.copy(slot, previous);
            self.copy(queue.falsity, slot);
            previous
        });
        self.copy(queue.node, current);
        self.copy(queue.falsity, pending);
        let (result, failed, packet) = self.observed_evaluated_call(
            target,
            receiver_value,
            argument_values,
            unhandled || rejection_only || alternate.is_some() || chain_catches(chain),
            if unhandled || chain_catches(chain) {
                true
            } else if rejection_only {
                parameter.is_some()
            } else {
                alternate
                    .as_ref()
                    .is_some_and(|(handler, _)| !handler.parameters.is_empty())
            },
        )?;
        let value = result.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        if let Some((fallback, _)) = alternate
            && !chain.is_empty()
            && !(chain_result(fallback)? == chain_result(handler)?)
        {
            refuse_then!(
                PromiseRejectionHandlerResultDiffersFromThe,
                "Promise rejection handler result differs from the fulfillment handler result"
            );
        };
        if chain_passes_value(rejection_only, chain) && !(chain_result(handler)? == value.ty) {
            refuse_then!(
                PromiseRejectionHandlerResultDiffersFromThe2,
                "Promise rejection handler result differs from the fulfilled value it replaces"
            );
        };
        if let Some(parameter) = &parameter
            && !rejection_only
            && !(parameter.declared.accepts(value.ty))
        {
            refuse_then!(
                PromiseHandlerParameterTypeMismatch,
                "Promise handler parameter type mismatch"
            );
        };
        self.copy(current, queue.node);
        let tag = self.int32_temporary().0;
        let normal = self.int32_literal(id).0;
        let suspended = self.int32_literal(deferred_tag(id)?).0;
        let complete = self.label();
        let tagged = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(complete));
        self.copy(suspended, tag);
        self.buffer.code.push(Instruction::Jump(tagged));
        self.mark(&complete);
        self.copy(normal, tag);
        self.mark(&tagged);
        self.copy(previous, current);
        self.copy(queue.empty, previous);
        let child_pending = self.temporary(ScalarKind::Boolean).slot;
        self.copy(pending, child_pending);
        self.copy(previous_pending, pending);
        let parent_waiting = waiting.zip(previous_waiting).map(|(slot, previous)| {
            let value = self.temporary(ScalarKind::Boolean).slot;
            self.copy(slot, value);
            self.copy(previous, slot);
            value
        });
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        self.store_then_outcome(
            ThenOutcome {
                node: queue.node,
                status: if has_status {
                    captures_end(capture_offset, captures.len()) + 1
                } else {
                    alternate.map_or(2, |(_, values)| {
                        captures_end(capture_offset, captures.len() + values.len())
                    })
                },
                has_status,
                has_alternate: alternate.is_some(),
                failed,
                packet,
                value,
                stores_value: chain_passes_value(rejection_only, chain)
                    || (parameter.is_some() && !rejection_only),
            },
            &mut indices,
        )?;
        self.async_jobs.as_mut().unwrap().handlers[handler_index].result =
            if rejection_only && !chain_passes_value(rejection_only, chain) {
                ValueType::UNKNOWN
            } else {
                value.ty
            };
        let done = self.label();
        if let Some(parent_waiting) = parent_waiting {
            let enqueue = self.label();
            self.push(parent_waiting);
            self.buffer.code.push(Instruction::JumpIfFalse(enqueue));
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&enqueue);
        }
        self.enqueue_launch(child_pending, done, &mut indices)?;
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        Ok(())
    }

    fn prepare_handler(
        &mut self,
        handler: &PromiseHandler,
        rejection_only: bool,
    ) -> Result<PreparedHandler> {
        check_handler(
            handler,
            rejection_only,
            self.storage.object_receiver.is_none(),
        )?;
        let parameter = handler.parameters.first().cloned();
        let captures: Vec<_> = handler
            .captures
            .iter()
            .map(|id| {
                let by_value = handler.snapshots.contains(id);
                Ok((*id, self.captured_value(*id, by_value)?))
            })
            .collect::<Result<_>>()?;
        Ok((parameter, captures))
    }

    /// The value a handler captures, which registration copies into its job.
    fn captured_value(&mut self, id: BindingId, by_value: bool) -> Result<Value> {
        // A `const` counter in an Int32 cell is read as the number that it is. Why not its place:
        // the cell is typed and marked as a counter's, which a handler reading a number is not.
        if self.int32_counters.contains(&id)
            && (by_value || !self.facts.assigned_locals.contains(&id))
        {
            return Ok(Value::from(self.int32_counter_read(id)?));
        }
        let place = self.lookup(id)?;
        if !((by_value || !place.mutable)
            && matches!(
                place.value.ty.payload,
                None | Some(
                    PayloadKind::Scalar(_)
                        | PayloadKind::Object(_)
                        | PayloadKind::Builtin(BuiltinKind::Promise)
                )
            ))
        {
            refuse_then!(
                PromiseHandlersCurrentlyCaptureOnlyImmutableScalar,
                "Promise handlers currently capture only immutable scalar bindings"
            );
        };
        Ok(place.value)
    }

    pub(super) fn handler_throws(&self, body: &PromiseHandlerBody) -> bool {
        handler_throws(self.facts, body)
    }

    #[allow(clippy::too_many_arguments)]
    fn register_fulfillment_chain(
        &mut self,
        root: usize,
        root_handler: &PromiseHandler,
        root_environment: usize,
        root_rejection_only: bool,
        root_has_alternate: bool,
        unhandled: bool,
        chain: &[PreparedChain<'_>],
    ) -> Result<()> {
        let mut previous = root;
        let mut previous_handler = root_handler;
        let mut environment = root_environment;
        let mut capture_start = 0;
        let carry_rejection = unhandled || chain_catches(chain);
        if !root_has_alternate && (carry_rejection || root_rejection_only) {
            self.async_jobs.as_mut().unwrap().handlers[root].chain_status =
                Some(root_environment + 1);
        }
        for stage in chain {
            let output = chain_result(previous_handler)?;
            let parameter = stage.handler.parameters.first().cloned();
            if let Some(parameter) = &parameter {
                // `check_handler` refused a rejection handler without the unknown carrier. A
                // fulfillment handler is chained only after a primitive result
                // ("intermediate Promise handler results require primitive values"), and lowering
                // refuses a primitive that does not fit the parameter's storage ("runtime value
                // does not fit the declared storage type"), Single and Number included.
                debug_assert!(if stage.rejection_only {
                    parameter.declared == ValueType::UNKNOWN
                } else {
                    parameter.declared.accepts(output)
                });
            }
            let id = self.async_jobs.as_ref().unwrap().handlers.len();
            let target = self.label();
            let captures: Vec<_> = stage.captures.iter().map(|(_, value)| value.ty).collect();
            self.async_jobs.as_mut().unwrap().handlers[previous].continuation = Some(ChainNext {
                target,
                environment_index: environment,
                capture_start,
                captures: captures.clone(),
                output_type: output,
                carry_rejection,
            });
            previous = id;
            environment = captures_end(NODE_DIRECT_CAPTURES, captures.len());
            capture_start += 2 * captures.len();
            self.async_jobs
                .as_mut()
                .unwrap()
                .handlers
                .push(PendingHandler {
                    body: Some(stage.handler.body.clone()),
                    parameter,
                    result: if stage.rejection_only {
                        ValueType::UNKNOWN
                    } else {
                        output
                    },
                    captures: stage
                        .captures
                        .iter()
                        .map(|(id, value)| (*id, value.ty))
                        .collect(),
                    rejection_only: stage.rejection_only,
                    direct_entry: Some(target),
                    chain_status: carry_rejection.then_some(environment + 1),
                    ..Default::default()
                });
            previous_handler = stage.handler;
        }
        Ok(())
    }

    fn store_chain_environment(
        &mut self,
        node: SlotId,
        index: usize,
        chain: &[PreparedChain<'_>],
    ) -> Result<()> {
        let count = chain
            .iter()
            .map(|stage| stage.captures.len())
            .sum::<usize>();
        let length = self
            .int32_literal(
                i32::try_from(2 * count).context("too many items for an Int32 count or index")?,
            )
            .0;
        let environment = self.object_slot();
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length], environment);
        let mut indices = HashMap::default();
        let mut position = 0;
        for stage in chain {
            for (_, value) in &stage.captures {
                if let Some(slot) = value.payload {
                    self.store_frame_slot(&mut indices, environment, position, slot)?;
                }
                if let Some(slot) = value.tag {
                    self.store_frame_slot(&mut indices, environment, position + 1, slot)?;
                }
                position += 2;
            }
        }
        self.store_frame_slot(&mut indices, node, index, environment)?;
        let empty = self.null_object();
        self.copy(empty, environment);
        Ok(())
    }

    pub(crate) fn discard_then(
        &mut self,
        promise: &Expr,
        fulfilled: &Option<Box<PromiseHandler>>,
        rejected: &Option<Box<PromiseHandler>>,
    ) -> Result<()> {
        let plan = then_plan(promise, fulfilled, rejected);
        let mut chain = Vec::new();
        for step in &plan.steps {
            match *step {
                ThenStep::Result(handler) => {
                    chain_result(handler)?;
                }
                ThenStep::Prepare(handler, rejection_only) => {
                    let (_, captures) = self.prepare_handler(handler, rejection_only)?;
                    chain.push(PreparedChain {
                        handler,
                        captures,
                        rejection_only,
                    });
                }
            }
        }
        self.discard_then_inner(
            plan.inner,
            plan.fulfilled,
            plan.rejected,
            plan.delayed,
            plan.following,
            &chain,
        )
    }

    /// Drops the Promise of a project async call that may reject, as `call().then(() => {})` does.
    pub(crate) fn discard_started(&mut self, call: &Expr) -> Result<()> {
        let nothing = PromiseHandler {
            parameters: Vec::new(),
            captures: Vec::new(),
            snapshots: Vec::new(),
            captures_caught: Vec::new(),
            captures_this: false,
            thenable_free_source: false,
            asynchronous: None,
            return_kind: ReturnKind::Void,
            body: PromiseHandlerBody::Block(Block {
                bindings: Vec::new(),
                statements: Vec::new(),
            }),
        };
        self.discard_then_inner(call, Some(&nothing), None, false, None, &[])
    }

    fn store_discard_then_frame(
        &mut self,
        queue: QueueCells,
        frame: DiscardFrame<'_>,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let DiscardFrame {
            chain,
            alternate,
            captures,
            parameter,
            rejection_only,
            value,
            failed,
            packet,
            unhandled,
        } = frame;
        let has_status = unhandled || chain_has_status(rejection_only, alternate.is_some(), chain);
        let status = if has_status {
            captures_end(NODE_DIRECT_CAPTURES, captures.len())
        } else {
            alternate.as_ref().map_or(2, |(_, _, values)| {
                captures_end(NODE_CAPTURES, captures.len() + values.len())
            })
        };
        if has_status {
            self.store_frame_slot(indices, queue.node, status, queue.falsity)?;
        }
        if let Some(failed) = failed {
            self.store_frame_slot(indices, queue.node, status, failed)?;
        }
        if let Some(packet) = packet {
            self.store_frame_slot(
                indices,
                queue.node,
                if alternate.is_some() || has_status {
                    status + 1
                } else {
                    3
                },
                packet,
            )?;
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        if chain_passes_value(rejection_only, chain) || (parameter.is_some() && !rejection_only) {
            if let Some(slot) = value.payload {
                self.store_frame_slot(indices, queue.node, NODE_VALUE_PAYLOAD, slot)?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(indices, queue.node, NODE_VALUE_TAG, slot)?;
            }
        }
        for (index, (_, value)) in captures.iter().enumerate() {
            if let Some(slot) = value.payload {
                self.store_frame_slot(
                    indices,
                    queue.node,
                    capture_payload_cell(NODE_CAPTURES, index),
                    slot,
                )?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(
                    indices,
                    queue.node,
                    capture_tag_cell(NODE_CAPTURES, index),
                    slot,
                )?;
            }
        }
        if let Some((_, _, values)) = &alternate {
            for (index, (_, value)) in values.iter().enumerate() {
                if let Some(slot) = value.payload {
                    self.store_frame_slot(
                        indices,
                        queue.node,
                        capture_payload_cell(captures_end(NODE_CAPTURES, captures.len()), index),
                        slot,
                    )?;
                }
                if let Some(slot) = value.tag {
                    self.store_frame_slot(
                        indices,
                        queue.node,
                        capture_tag_cell(captures_end(NODE_CAPTURES, captures.len()), index),
                        slot,
                    )?;
                }
            }
        }
        if !chain.is_empty() {
            self.store_chain_environment(
                queue.node,
                captures_end(NODE_CAPTURES, captures.len()) + alternate_extent(alternate),
                chain,
            )?;
        }
        Ok(())
    }

    /// Resolves the call a dropped `then` is attached to: whether it resolves a Promise, the
    /// cell it reads, and the project call when it has one.
    #[allow(clippy::type_complexity)]
    fn discard_then_target<'a>(
        &self,
        target: &'a CallTarget,
        receiver: Option<&'a Expr>,
        arguments: &[Expr],
        observes_rejection: bool,
    ) -> Result<(
        bool,
        Option<(&'a Expr, ValueType)>,
        Option<(FunctionId, CallableKind, Option<ShapeId>)>,
    )> {
        let resolved = matches!(target, CallTarget::Host(HostCall::PromiseResolve(_)));
        let cell = match (target, receiver) {
            (CallTarget::Host(HostCall::PromiseCellValue(ty, _)), Some(cell)) => Some((cell, *ty)),
            _ => None,
        };
        let project = match *target {
            CallTarget::Project {
                function,
                kind,
                shape,
            } => {
                if observes_rejection
                    && !(receiver
                        .iter()
                        .all(|value| !self.facts.exceptions.expression(value))
                        && arguments
                            .iter()
                            .all(|value| !self.facts.exceptions.expression(value)))
                {
                    refuse_then!(
                        PromiseRejectionHandlingRequiresNonThrowingCall,
                        "Promise rejection handling requires non-throwing call arguments"
                    );
                };
                Some((function, kind, shape))
            }
            CallTarget::Host(
                HostCall::PromiseReject
                | HostCall::PromiseResolve(_)
                | HostCall::PromiseCellValue(..),
            ) => None,
            _ => {
                refuse_then!(
                    PromiseThenCurrentlyRequiresADirectInternal,
                    "Promise.then currently requires a direct internal async call"
                );
            }
        };
        Ok((resolved, cell, project))
    }

    fn discard_then_inner(
        &mut self,
        promise: &Expr,
        fulfilled: Option<&PromiseHandler>,
        rejected: Option<&PromiseHandler>,
        delayed: bool,
        following: Option<&PromiseHandler>,
        chain: &[PreparedChain<'_>],
    ) -> Result<()> {
        let promise = settled_receiver(self.program, promise);
        // The handlers of a dropped call do nothing. They observe a rejection only so that the
        // rejection is not the program's, so a callee that cannot reject needs no observation, and
        // an exception of its receiver or arguments stays the caller's to catch.
        if chain.is_empty()
            && following.is_none()
            && fulfilled.is_some_and(does_nothing)
            && rejected.is_some_and(does_nothing)
            && let ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } = &promise.kind
            && !self.facts.exceptions.escapes(*function)
        {
            return self.discard_then_inner(promise, fulfilled, None, delayed, following, chain);
        }
        let rejection_only = fulfilled.is_none() && rejected.is_some();
        let handled = rejected.is_some() || chain_catches(chain);
        let ExprKind::Call {
            target,
            receiver,
            arguments,
        } = &promise.kind
        else {
            refuse_then!(
                PromiseThenCurrentlyRequiresADirectInternal,
                "Promise.then currently requires a direct internal async call"
            );
        };
        let unhandled = !handled && self.source_may_reject(target, receiver.as_deref());
        let observes_rejection = handled || unhandled;
        let (resolved, cell, project) =
            self.discard_then_target(target, receiver.as_deref(), arguments, observes_rejection)?;
        let Some(handler) = fulfilled.as_ref().or(rejected.as_ref()) else {
            refuse_then!(
                PromiseThenCurrentlyRequiresAFulfillmentHandler,
                "Promise.then currently requires a fulfillment handler"
            );
        };
        let (parameter, captures) = self.prepare_handler(handler, rejection_only)?;
        let alternate = if fulfilled.is_some() || following.is_some() {
            following
                .or(rejected)
                .map(|handler| {
                    let (parameter, captures) = self.prepare_handler(handler, true)?;
                    Ok::<_, anyhow::Error>((handler, parameter, captures))
                })
                .transpose()?
        } else {
            None
        };
        if project.is_none() && !resolved && cell.is_none() {
            // No handler of the chain runs: the reason only has to be reported.
            if unhandled {
                return self.report_static_reject(arguments);
            }
            if !(chain.is_empty()) {
                refuse_then!(
                    PromiseRejectFulfillmentChainsAreNotSupported,
                    "Promise.reject fulfillment chains are not supported yet"
                );
            };
            if following.is_some() {
                return self.discard_static_reject(
                    arguments, handler, parameter, &captures, false, alternate,
                );
            }
            if let Some((handler, parameter, captures)) = alternate {
                return self.discard_static_reject(
                    arguments, handler, parameter, &captures, delayed, None,
                );
            }
            return self
                .discard_static_reject(arguments, handler, parameter, &captures, delayed, None);
        }
        let function = project.map(|(function, _, _)| function);
        if let Some((function, kind, shape)) = project
            && self.mode.outlined
            && self.facts.suspending_functions.contains(&function)
        {
            return self.discard_suspending_then(
                CallTarget::Project {
                    function,
                    kind,
                    shape,
                },
                receiver.as_deref(),
                arguments,
                PromiseCallbacks {
                    handler,
                    captures: &captures,
                    rejection_only,
                    delayed,
                    alternate: alternate
                        .as_ref()
                        .map(|(handler, _, captures)| (*handler, captures.as_slice())),
                    chain,
                    unhandled,
                },
            );
        }
        // Why only when observed: the flag is read with the call's failure, and an observed call's
        // operands cannot throw, while a throw would skip the restore below.
        let outer_awaited_rejection = function
            .is_some_and(|function| {
                observes_rejection && self.facts.tail_await_functions.contains(&function)
            })
            .then(|| self.isolate_awaited_rejection());
        let mut pending_cell = None;
        let (result, failed, packet) = if let Some((function, kind, shape)) = project {
            self.observed_async_call(
                CallTarget::Project {
                    function,
                    kind,
                    shape,
                },
                receiver.as_deref(),
                arguments,
                observes_rejection,
                if unhandled || chain_catches(chain) {
                    true
                } else if rejection_only {
                    parameter.is_some()
                } else {
                    alternate
                        .as_ref()
                        .is_some_and(|(_, parameter, _)| parameter.is_some())
                },
            )?
        } else if let Some((cell, ty)) = cell {
            require_settled(ty)?;
            if self.mode.outlined && self.facts.pending_cells {
                // The cell may be pending: the handler's node waits for it and reads it when it runs.
                pending_cell = Some((self.expression(cell)?, ty));
                (Some(Value::absent(ty)), None, None)
            } else {
                let (value, failed, packet) = self.read_settled_promise(cell, ty)?;
                (Some(value), Some(failed), Some(packet))
            }
        } else {
            (Some(self.settled_value(arguments)?), None, None)
        };
        let value = result.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        if let Some((fallback, _, _)) = &alternate
            && !chain.is_empty()
            && !(chain_result(fallback)? == chain_result(handler)?)
        {
            refuse_then!(
                PromiseRejectionHandlerResultDiffersFromThe,
                "Promise rejection handler result differs from the fulfillment handler result"
            );
        };
        if chain_passes_value(rejection_only, chain) && !(chain_result(handler)? == value.ty) {
            refuse_then!(
                PromiseRejectionHandlerResultDiffersFromThe2,
                "Promise rejection handler result differs from the fulfilled value it replaces"
            );
        };
        if let Some(parameter) = &parameter
            && !rejection_only
            && !(parameter.declared.accepts(value.ty))
        {
            refuse_then!(
                PromiseHandlerParameterTypeMismatch,
                "Promise handler parameter type mismatch"
            );
        };
        if !self.mode.outlined {
            let done = self.label();
            if let Some(failed) = failed {
                self.push(failed);
                self.buffer.code.push(Instruction::JumpIfFalse(done));
            }
            let mut callback = self.clone();
            if rejection_only
                && let Some(id) =
                    rethrow_parameter(&self.facts.index, &handler.body, parameter.as_ref())
            {
                let packet = callback.exception_packet_slot();
                callback.control.promise_rethrows.insert(id, packet);
            }
            let validation_value = if rejection_only && parameter.is_some() {
                Some(callback.allocate(ValueType::UNKNOWN))
            } else {
                Some(value)
            };
            let mut chain_value = callback.emit_async_handler(
                &handler.body,
                parameter.as_ref(),
                validation_value,
                &captures,
                if chain.is_empty() {
                    None
                } else {
                    Some(chain_result(handler)?)
                },
            )?;
            for (index, stage) in chain.iter().enumerate() {
                chain_value = callback.emit_async_handler(
                    &stage.handler.body,
                    stage.handler.parameters.first(),
                    chain_value,
                    &stage.captures,
                    if index + 1 == chain.len() {
                        None
                    } else {
                        Some(chain_result(stage.handler)?)
                    },
                )?;
            }
            if let Some((handler, parameter, captures)) = &alternate {
                callback.expand_rejection_handler(handler, parameter.as_ref(), captures)?;
            }
            self.adopt_calls(callback);
            self.mark(&done);
            return Ok(());
        }
        self.enqueue_discard_then(DiscardThen {
            frame: DiscardFrame {
                chain,
                alternate: &alternate,
                captures: &captures,
                parameter: &parameter,
                rejection_only,
                value,
                failed,
                packet,
                unhandled,
            },
            handler,
            function,
            delayed,
            outer_awaited_rejection,
            cell: pending_cell,
        })
    }

    /// Queues the handlers of a `then` whose promise is dropped, once the call that produces it
    /// has been emitted.
    fn enqueue_discard_then(&mut self, then: DiscardThen<'_>) -> Result<()> {
        let DiscardThen {
            frame,
            handler,
            function,
            delayed,
            outer_awaited_rejection,
            cell,
        } = then;
        let DiscardFrame {
            chain,
            alternate,
            captures,
            parameter,
            rejection_only,
            value,
            failed,
            packet,
            unhandled,
        } = frame;
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let id = i32::try_from(jobs.handlers.len())
            .context("too many items for an Int32 count or index")?;
        let handler_index = usize::try_from(id)?;
        let deferred =
            function.is_some_and(|function| self.facts.tail_await_functions.contains(&function));
        let has_status = unhandled || chain_has_status(rejection_only, alternate.is_some(), chain);
        let node_size = captures_end(NODE_CAPTURES, captures.len())
            + alternate_extent(alternate)
            + usize::from(!chain.is_empty() || unhandled)
            + 2 * usize::from(has_status)
            + usize::from(cell.is_some());
        let cell_outcome = cell.map(|(_, ty)| CellOutcome {
            cell_index: node_size - 1,
            ty,
            status: if has_status {
                captures_end(NODE_DIRECT_CAPTURES, captures.len())
            } else {
                alternate.as_ref().map_or(2, |(_, _, values)| {
                    captures_end(NODE_CAPTURES, captures.len() + values.len())
                })
            },
            has_status,
            has_alternate: alternate.is_some(),
            stores_value: chain_passes_value(rejection_only, chain)
                || (parameter.is_some() && !rejection_only),
        });
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                body: Some(handler.body.clone()),
                parameter: parameter.clone(),
                chain_status: unhandled.then(|| captures_end(NODE_DIRECT_CAPTURES, captures.len())),
                cell_outcome,
                result: if rejection_only && !chain_passes_value(rejection_only, chain) {
                    ValueType::UNKNOWN
                } else {
                    value.ty
                },
                captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                deferred,
                rejection_only,
                alternate: alternate.as_ref().map(|(handler, parameter, captures)| {
                    AlternateHandler {
                        delayed,
                        delayed_id: None,
                        body: handler.body.clone(),
                        parameter: parameter.clone(),
                        captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                    }
                }),
                ..Default::default()
            });
        if !chain.is_empty() {
            self.register_fulfillment_chain(
                handler_index,
                handler,
                captures_end(NODE_CAPTURES, captures.len()) + alternate_extent(alternate),
                rejection_only,
                alternate.is_some(),
                unhandled,
                chain,
            )?;
        }
        let id_slot = if deferred {
            let delayed = self.int32_literal(deferred_tag(id)?).0;
            let tag = self.int32_temporary().0;
            self.copy(delayed, tag);
            if let Some(failed) = failed {
                let flag = self.async_jobs.as_ref().unwrap().awaited_rejection;
                let done = self.label();
                self.push(failed);
                self.buffer.code.push(Instruction::JumpIfFalse(done));
                let at_once = self.label();
                self.push(flag);
                self.buffer.code.push(Instruction::JumpIfFalse(at_once));
                self.buffer.code.push(Instruction::Jump(done));
                self.mark(&at_once);
                let plain = self.int32_literal(id).0;
                self.copy(plain, tag);
                self.mark(&done);
            }
            tag
        } else {
            self.int32_literal(id).0
        };
        if let Some(saved) = outer_awaited_rejection {
            self.restore_awaited_rejection(saved);
        }
        let size = self
            .int32_literal(
                i32::try_from(node_size).context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(queue, size, queue.node);
        let mut indices = HashMap::default();
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, id_slot)?;
        self.store_discard_then_frame(
            queue,
            DiscardFrame {
                chain,
                alternate,
                captures,
                parameter,
                rejection_only,
                value,
                failed,
                packet,
                unhandled,
            },
            &mut indices,
        )?;
        let first = self.label();
        let done = self.label();
        let Some((cell, _)) = cell else {
            self.note_prefix_scan_enqueue(queue);
            self.enqueue_async_job(queue, first, done)?;
            return Ok(());
        };
        // A pending cell queues the node when it settles; a settled one queues it now.
        let cell_index = cell_outcome.expect("cell outcome").cell_index;
        self.store_frame_slot(&mut indices, queue.node, cell_index, cell.slot())?;
        self.observe_cell(cell.slot())?;
        let boxed = self.boxed_slot();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, cell.slot(), boxed, PENDING_CELL, pending)?;
        let settled = self.label();
        let end = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(settled));
        let node = queue.node;
        self.append_waiter(cell.slot(), node, true, &mut indices)?;
        self.copy(queue.empty, node);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&settled);
        self.note_prefix_scan_enqueue(queue);
        self.enqueue_async_job(queue, first, done)?;
        self.mark(&end);
        Ok(())
    }

    /// The value `Promise.resolve(value)` fulfills with. A reference could be a thenable, whose
    /// `then` the resolution would call, so only values that cannot have one are admitted.
    fn settled_value(&mut self, arguments: &[Expr]) -> Result<Value> {
        let Some(argument) = arguments.first() else {
            return Ok(Value::absent(ValueType::UNDEFINED));
        };
        let value = self.expression(argument)?;
        if !settled_scalar(value.ty) {
            refuse_then!(
                PromiseResolveValueThenSupportsANumber,
                "Promise.resolve(value).then supports a number, string, boolean, null, undefined or a project async call: another value could be a thenable"
            );
        };
        Ok(value)
    }

    /// Whether the Promise of this call can be rejected.
    fn source_may_reject(&self, target: &CallTarget, receiver: Option<&Expr>) -> bool {
        source_may_reject(self.facts, target, receiver)
    }

    /// `Promise.reject(reason)` whose `then` chain has no rejection handler: one reaction job later
    /// the reason is an unhandled rejection.
    fn report_static_reject(&mut self, arguments: &[Expr]) -> Result<()> {
        let reason = arguments
            .first()
            .map(|arg| self.expression(arg))
            .transpose()?
            .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        if !self.mode.outlined {
            return Ok(());
        }
        self.capture_exception(reason)?;
        let packet = self.exception_packet_slot();
        self.copy(self.control.pending_exception.0, packet);
        let empty = self.null_object();
        self.copy(empty, self.control.pending_exception.0);
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let id = i32::try_from(jobs.handlers.len())
            .context("too many items for an Int32 count or index")?;
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                chain_status: Some(NODE_REJECTED),
                ..Default::default()
            });
        let size = self
            .int32_literal(
                i32::try_from(NODE_CAPTURES)
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(queue, size, queue.node);
        let mut indices = HashMap::default();
        let tag = self.int32_literal(id).0;
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        self.store_frame_slot(&mut indices, queue.node, NODE_REJECTED, queue.truth)?;
        self.store_frame_slot(&mut indices, queue.node, NODE_REJECTION_PACKET, packet)?;
        let empty = self.null_object();
        self.copy(empty, packet);
        let first = self.label();
        let done = self.label();
        self.note_prefix_scan_enqueue(queue);
        self.enqueue_async_job(queue, first, done)?;
        Ok(())
    }

    /// Takes over the calls a handler expanded in `callback`, a copy of this emitter: they are
    /// calls of the program, so their arguments shape the callees' frames.
    fn adopt_calls(&mut self, callback: Self) {
        self.call.contracts = callback.call.contracts;
        self.call.invoked = callback.call.invoked;
    }

    /// Expands a rejection handler for admission, with a reason of unknown type.
    fn expand_rejection_handler(
        &mut self,
        handler: &PromiseHandler,
        parameter: Option<&Binding>,
        captures: &[(BindingId, Value)],
    ) -> Result<()> {
        if let Some(id) = rethrow_parameter(&self.facts.index, &handler.body, parameter) {
            let packet = self.exception_packet_slot();
            self.control.promise_rethrows.insert(id, packet);
        }
        let value = parameter.map(|_| self.allocate(ValueType::UNKNOWN));
        self.emit_async_handler(&handler.body, parameter, value, captures, None)?;
        Ok(())
    }

    fn discard_static_reject(
        &mut self,
        arguments: &[Expr],
        handler: &PromiseHandler,
        parameter: Option<Binding>,
        captures: &[(BindingId, Value)],
        delayed: bool,
        alternate: Option<PreparedAlternate<'_>>,
    ) -> Result<()> {
        let reason = arguments
            .first()
            .map(|arg| self.expression(arg))
            .transpose()?
            .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        if !self.mode.outlined {
            let mut callback = self.clone();
            callback.expand_rejection_handler(handler, parameter.as_ref(), captures)?;
            if let Some((handler, parameter, captures)) = &alternate {
                callback.expand_rejection_handler(handler, parameter.as_ref(), captures)?;
            }
            self.adopt_calls(callback);
            return Ok(());
        }
        let packet = if parameter.is_some() {
            self.capture_exception(reason)?;
            let packet = self.exception_packet_slot();
            self.copy(self.control.pending_exception.0, packet);
            let empty = self.null_object();
            self.copy(empty, self.control.pending_exception.0);
            Some(packet)
        } else {
            None
        };
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let id = i32::try_from(jobs.handlers.len())
            .context("too many items for an Int32 count or index")?;
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                body: Some(handler.body.clone()),
                parameter,
                captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                rejection_only: true,
                alternate: alternate.as_ref().map(|(handler, parameter, captures)| {
                    AlternateHandler {
                        delayed: true,
                        delayed_id: None,
                        body: handler.body.clone(),
                        parameter: parameter.clone(),
                        captures: captures.iter().map(|(id, value)| (*id, value.ty)).collect(),
                    }
                }),
                ..Default::default()
            });
        let queue_id = if delayed {
            let relay = i32::try_from(self.async_jobs.as_ref().unwrap().handlers.len())
                .context("too many items for an Int32 count or index")?;
            self.async_jobs
                .as_mut()
                .unwrap()
                .handlers
                .push(PendingHandler {
                    relay_to: Some(id),
                    ..Default::default()
                });
            relay
        } else {
            id
        };
        let extra = alternate
            .as_ref()
            .map_or(0, |(_, _, values)| 2 * values.len() + 2);
        let size = self
            .int32_literal(
                i32::try_from(captures_end(NODE_CAPTURES, captures.len()) + extra)
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(queue, size, queue.node);
        let mut indices = HashMap::default();
        let tag = self.int32_literal(queue_id).0;
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        let status = alternate.as_ref().map_or(2, |(_, _, values)| {
            captures_end(NODE_CAPTURES, captures.len() + values.len())
        });
        self.store_frame_slot(&mut indices, queue.node, status, queue.truth)?;
        if let Some(packet) = packet {
            self.store_frame_slot(
                &mut indices,
                queue.node,
                if alternate.is_some() { status + 1 } else { 3 },
                packet,
            )?;
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        for (index, (_, value)) in captures.iter().enumerate() {
            if let Some(slot) = value.payload {
                self.store_frame_slot(
                    &mut indices,
                    queue.node,
                    capture_payload_cell(NODE_CAPTURES, index),
                    slot,
                )?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(
                    &mut indices,
                    queue.node,
                    capture_tag_cell(NODE_CAPTURES, index),
                    slot,
                )?;
            }
        }
        if let Some((_, _, values)) = &alternate {
            for (index, (_, value)) in values.iter().enumerate() {
                if let Some(slot) = value.payload {
                    self.store_frame_slot(
                        &mut indices,
                        queue.node,
                        capture_payload_cell(captures_end(NODE_CAPTURES, captures.len()), index),
                        slot,
                    )?;
                }
                if let Some(slot) = value.tag {
                    self.store_frame_slot(
                        &mut indices,
                        queue.node,
                        capture_tag_cell(captures_end(NODE_CAPTURES, captures.len()), index),
                        slot,
                    )?;
                }
            }
        }
        let first = self.label();
        let done = self.label();
        self.note_prefix_scan_enqueue(queue);
        self.enqueue_async_job(queue, first, done)?;
        Ok(())
    }
}

/// The refusals about one Promise handler that need only the handler and the program facts.
/// `object_receiver_free` is whether the enclosing function has no object receiver: a body
/// emitted for a receiver cannot capture `this`.
fn source_may_reject(
    facts: &ProgramFacts<'_>,
    target: &CallTarget,
    receiver: Option<&Expr>,
) -> bool {
    match *target {
        CallTarget::Project { function, .. } => facts.exceptions.escapes(function),
        CallTarget::Host(HostCall::PromiseReject) => true,
        CallTarget::Host(HostCall::PromiseCellValue(..)) => {
            receiver.is_none_or(|cell| facts.exceptions.cell_may_reject(cell))
        }
        _ => false,
    }
}

pub(super) fn check_handler(
    handler: &PromiseHandler,
    rejection_only: bool,
    object_receiver_free: bool,
) -> Result<()> {
    if !(!rejection_only
        || handler
            .parameters
            .first()
            .is_none_or(|p| p.declared == ValueType::UNKNOWN))
    {
        refuse_then!(
            PromiseRejectionReasonRequiresAnUnknownCarrier,
            "Promise rejection reason requires an unknown carrier"
        );
    };
    if !(handler.parameters.len() <= 1
        && handler.captures_caught.is_empty()
        && (!handler.captures_this || object_receiver_free))
    {
        refuse_then!(
            CapturingPromiseHandlersAreNotSupportedYet,
            "capturing Promise handlers are not supported yet"
        );
    };
    // The lifting made a function of a handler whose Promise it can adopt.
    if typeudon_hir_passes::lift_promise_handlers::may_return_promise(handler) {
        refuse_then!(
            APromiseHandlerThatReturnsAPromise,
            "a Promise handler that returns a Promise is not supported: the chain would adopt its state"
        );
    };
    if !typeudon_hir_passes::lift_promise_handlers::statement_form(handler) {
        refuse_then!(
            EffectfulPromiseHandlersAreNotSupportedYet,
            "effectful Promise handlers are not supported yet"
        );
    };
    Ok(())
}

// The explicit scan below is not a copy of `exception_flow`'s rule that could be dropped in
// its favour: `exception_flow` omits a throw or Copy that range or proof analysis marks
// unreachable, but the emitter still emits that statement, and `raise` needs an exception
// destination there. Asking `exception_flow` alone would leave an emitted dead throw without one.
pub(super) fn handler_throws(facts: &ProgramFacts<'_>, body: &PromiseHandlerBody) -> bool {
    let index = &facts.index;
    let span = index.handler_span(body);
    let explicit = index.contains(hir::flow::Kind::Throw, span)
        || index.contains(hir::flow::Kind::ArrayCopy, span);
    explicit
        || match body {
            PromiseHandlerBody::Expression(body) => facts.exceptions.expression(body),
            PromiseHandlerBody::Block(block) => facts.exceptions.block(block),
        }
}

/// The refusals of a dropped `then` expression that need only the program and its facts, in the
/// order the emitter makes them. A `then` whose Promise or handlers come in a shape the emitter
/// admits later (a program-dependent capture, a value type) is not decided here.
pub(crate) fn check_then(
    program: &Program,
    facts: &ProgramFacts<'_>,
    promise: &Expr,
    fulfilled: &Option<Box<PromiseHandler>>,
    rejected: &Option<Box<PromiseHandler>>,
) -> Result<()> {
    let plan = then_plan(promise, fulfilled, rejected);
    let mut catches = false;
    let mut chained = false;
    for step in &plan.steps {
        match *step {
            ThenStep::Result(handler) => {
                chain_result(handler)?;
            }
            ThenStep::Prepare(handler, rejection_only) => {
                check_handler(handler, rejection_only, true)?;
                chained = true;
                catches = rejection_only;
            }
        }
    }
    let (fulfilled, mut rejected) = (plan.fulfilled, plan.rejected);
    let promise = settled_receiver(program, plan.inner);
    if !chained
        && plan.following.is_none()
        && fulfilled.is_some_and(does_nothing)
        && rejected.is_some_and(does_nothing)
        && let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &promise.kind
        && !facts.exceptions.escapes(*function)
    {
        rejected = None;
    }
    let rejection_only = fulfilled.is_none() && rejected.is_some();
    let handled = rejected.is_some() || catches;
    let ExprKind::Call {
        target,
        receiver,
        arguments,
    } = &promise.kind
    else {
        refuse_then!(
            PromiseThenCurrentlyRequiresADirectInternal,
            "Promise.then currently requires a direct internal async call"
        );
    };
    let unhandled = !handled && source_may_reject(facts, target, receiver.as_deref());
    match *target {
        CallTarget::Project { .. } => {
            if (handled || unhandled)
                && !(receiver
                    .iter()
                    .all(|value| !facts.exceptions.expression(value))
                    && arguments
                        .iter()
                        .all(|value| !facts.exceptions.expression(value)))
            {
                refuse_then!(
                    PromiseRejectionHandlingRequiresNonThrowingCall,
                    "Promise rejection handling requires non-throwing call arguments"
                );
            };
        }
        CallTarget::Host(
            HostCall::PromiseReject | HostCall::PromiseResolve(_) | HostCall::PromiseCellValue(..),
        ) => {}
        _ => {
            refuse_then!(
                PromiseThenCurrentlyRequiresADirectInternal,
                "Promise.then currently requires a direct internal async call"
            );
        }
    }
    let Some(handler) = fulfilled.or(rejected) else {
        refuse_then!(
            PromiseThenCurrentlyRequiresAFulfillmentHandler,
            "Promise.then currently requires a fulfillment handler"
        );
    };
    check_handler(handler, rejection_only, true)?;
    if (fulfilled.is_some() || plan.following.is_some())
        && let Some(alternate) = plan.following.or(rejected)
    {
        check_handler(alternate, true, true)?;
    }
    if matches!(
        (target, receiver),
        (CallTarget::Host(HostCall::PromiseReject), _)
            | (CallTarget::Host(HostCall::PromiseCellValue(..)), None)
    ) && chained
        && !unhandled
    {
        refuse_then!(
            PromiseRejectFulfillmentChainsAreNotSupported,
            "Promise.reject fulfillment chains are not supported yet"
        );
    };
    Ok(())
}

/// A handler with no parameter, capture or statement.
fn does_nothing(handler: &PromiseHandler) -> bool {
    handler.parameters.is_empty()
        && handler.captures.is_empty()
        && !handler.captures_this
        && matches!(&handler.body, PromiseHandlerBody::Block(block) if block.statements.is_empty())
}
