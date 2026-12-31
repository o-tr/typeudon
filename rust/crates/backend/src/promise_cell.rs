//! A Promise that is stored, passed or returned is a heap cell. `Promise.resolve(v)` and
//! `Promise.reject(r)` build a cell that is settled and never changes; the call of an async function
//! whose Promise is held (`async_jobs/cell.rs`) builds one that is pending until the function
//! finishes, and then settles once. Cells are `[rejected, value, value tag, rejection packet,
//! pending, first waiter, last waiter]`; the packet is what `capture_exception` builds, so awaiting
//! a rejected cell raises it as a `throw` would. A waiter is a record `[job frame, next waiter, handler]` of a
//! job that awaited the cell while it was pending, in the order they awaited. A `then` or `catch`
//! given to a pending cell is a waiter as well: its handler node takes the job's place, `handler` is
//! set, and the node reads the settled cell when it runs.
use super::*;
use crate::async_await::{may_be_adopted, require_settled};
use typeudon_externs::KnownExtern;

pub(super) const REJECTED_CELL: usize = 0;
pub(super) const VALUE_CELL: usize = 1;
pub(super) const TAG_CELL: usize = 2;
pub(super) const PACKET_CELL: usize = 3;
pub(super) const PENDING_CELL: usize = 4;
pub(super) const FIRST_WAITER_CELL: usize = 5;
pub(super) const LAST_WAITER_CELL: usize = 6;
/// Set once anything awaits the cell or takes a `then` of it.
pub(super) const OBSERVED_CELL: usize = 7;
/// The next rejected cell that waits to be checked.
pub(super) const UNOBSERVED_CELL: usize = 8;
pub(super) const CELLS: i32 = 9;
pub(super) const WAITER_JOB: usize = 0;
pub(super) const WAITER_NEXT: usize = 1;
pub(super) const WAITER_HANDLER: usize = 2;
pub(super) const WAITER_CELLS: i32 = 3;

/// Resolving with a thenable adopts its state, which a cell does not model.
fn refuse_adoption(ty: ValueType) -> Result<()> {
    if may_be_adopted(ty) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::PromiseResolveIsSupportedOnlyForA,
            format_args!(
                "Promise.resolve is supported only for a value that cannot be a thenable: an interface or unknown value may be adopted"
            ),
        ));
    }
    Ok(())
}

impl Emitter<'_> {
    /// Evaluated Promise and exception-packet operands share the cell/packet
    /// emitter. The general host dispatcher has no independent packet logic.
    pub(super) fn promise_value_host(
        &mut self,
        host: HostCall,
        receiver: Option<Value>,
        arguments: &[Value],
    ) -> Result<Value> {
        let receiver = || receiver.context("host receiver missing");
        match host {
            HostCall::PromiseCellReasonValue(ty) => self.cell_reason_value(receiver()?, ty),
            HostCall::PromiseCellReasonPacket(_) | HostCall::PromiseCellStartedReasonPacket(_) => {
                self.cell_reason_packet(receiver()?)
            }
            HostCall::ReasonPacketPack(ty) => self.reason_packet_pack(receiver()?, ty),
            HostCall::ReasonPacketValue(ty) => self.reason_packet_value(receiver()?, ty),
            HostCall::ReasonPacketIsPromise => self.reason_packet_is_promise(receiver()?),
            HostCall::ReasonPacketIsError => self.reason_packet_is_error(receiver()?),
            HostCall::ReasonPacketText => self.reason_packet_text(receiver()?),
            HostCall::PromiseCombinator { .. } => Err(crate::refusals::reject(
                crate::refusals::RuleId::PromiseAllAndPromiseRaceAreSupported,
                format_args!(
                    "Promise.all and Promise.race are supported only as the operand of an awaited expression statement"
                ),
            )),
            HostCall::PromiseReject => self.settled_promise(true, arguments),
            HostCall::PromiseResolve(held) => self.resolved_promise(&held, arguments),
            HostCall::PromiseExecutorCell { .. } => self.executor_cell(),
            HostCall::PromiseCellReason => {
                bail!("a rejection reason is read only as the operand of a throw")
            }
            HostCall::PromiseCellValue(..) => {
                bail!("a Promise value is read only as the operand of an await")
            }
            HostCall::PromiseStart => bail!("a started Promise runs its call itself"),
            HostCall::PromiseExecutorSettle { .. }
            | HostCall::PromiseExecutorAdopt
            | HostCall::PromiseExecutorPending
            | HostCall::PromiseExecutorResult => {
                unreachable!("executor settlement and adoption take unevaluated operands")
            }
            HostCall::PromiseAdopt(_) | HostCall::PromiseAdoptThenable { .. } => {
                bail!("an adopting Promise is lowered to a function before the backend")
            }
            _ => unreachable!("not a Promise host call"),
        }
    }

    /// No waiter can see the cell before the inline executor completes. Only its generated
    /// resolving calls can change the pending flag.
    pub(super) fn executor_cell(&mut self) -> Result<Value> {
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        let length = self.int32_literal(CELLS);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            cell.slot(),
        );
        let pending = self.literal(ScalarKind::Boolean, "true".into());
        self.store_frame_slot(
            &mut HashMap::default(),
            cell.slot(),
            PENDING_CELL,
            pending.slot,
        )?;
        Ok(cell)
    }

    /// The executor's host calls that take their operands unevaluated; `None` for any other.
    pub(super) fn executor_call(
        &mut self,
        host: &HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Result<Option<Value>> {
        let cell = || receiver.context("an executor call needs a cell");
        Ok(Some(match *host {
            HostCall::PromiseExecutorSettle {
                rejected,
                later,
                held,
            } => self.executor_settle(cell()?, rejected, later, held, arguments)?,
            HostCall::PromiseExecutorAdopt => self.executor_adopt(cell()?, arguments)?,
            HostCall::PromiseExecutorPending => self.executor_pending(cell()?)?,
            HostCall::PromiseExecutorResult => self.executor_result(cell()?)?,
            _ => return Ok(None),
        }))
    }

    fn executor_settle(
        &mut self,
        cell: &Expr,
        rejected: bool,
        later: bool,
        held: Option<ValueType>,
        arguments: &[Expr],
    ) -> Result<Value> {
        let cell = self.expression(cell)?;
        ensure!(
            cell.ty == ValueType::builtin(BuiltinKind::Promise) && arguments.len() <= 1,
            "executor settlement requires a Promise cell and at most one value"
        );
        // Arguments are evaluated even on a second resolving call; any exception from their
        // evaluation is handled by the executor's surrounding try/catch.
        let (value, caught) = match arguments {
            [
                Expr {
                    kind: ExprKind::Caught(binding),
                    ..
                },
            ] if rejected => {
                let packet = self
                    .catch_binding_packet(*binding)
                    .context("executor catch packet not in scope")?
                    .0;
                (Value::absent(ValueType::UNDEFINED), Some(packet))
            }
            [argument] => (self.expression(argument)?, None),
            [] => (Value::absent(ValueType::UNDEFINED), None),
            _ => unreachable!("at most one value"),
        };
        if !rejected {
            if !(!may_be_adopted(value.ty)) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::PromiseExecutorResolveIsSupportedOnlyFor,
                    format_args!(
                        "Promise executor resolve is supported only for a value that cannot be a thenable: an interface or unknown value may be adopted"
                    ),
                ));
            };
        } else if caught.is_none()
            && !(matches!(
                value.ty.payload,
                None | Some(
                    PayloadKind::Scalar(_)
                        | PayloadKind::Builtin(BuiltinKind::Error)
                        | PayloadKind::Unknown
                        | PayloadKind::OpaqueNonThenable
                )
            ))
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::PromiseExecutorRejectRequiresAPrimitiveOr,
                format_args!("Promise executor reject requires a primitive or Error reason"),
            ));
        };
        let value = self.held_value(held, value)?;
        let queue = if later {
            if self.draining_queue.is_none() {
                self.prepare_async_jobs();
            }
            self.draining_queue.or_else(|| self.job_queue())
        } else {
            None
        };
        let atomic_start = queue.map(|_| {
            let label = self.label();
            self.mark(&label);
            label
        });
        let mut indices = HashMap::default();
        let boxed = self.boxed_slot();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, cell.slot(), boxed, PENDING_CELL, pending)?;
        let end = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let state = self.literal(ScalarKind::Boolean, rejected.to_string());
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, state.slot)?;
        if rejected {
            if let Some(packet) = caught {
                self.store_frame_slot(&mut indices, cell.slot(), PACKET_CELL, packet)?;
            } else {
                self.capture_exception(value)?;
                let packet = self.control.pending_exception.0;
                self.store_frame_slot(&mut indices, cell.slot(), PACKET_CELL, packet)?;
                let empty = self.null_object();
                self.copy(empty, packet);
            }
        } else {
            let tag = self.tag(value);
            self.store_frame_slot(&mut indices, cell.slot(), TAG_CELL, tag)?;
            if let Some(payload) = value.payload {
                let absent = self.label();
                self.branch_if_absent(value, absent);
                self.store_frame_slot(&mut indices, cell.slot(), VALUE_CELL, payload)?;
                self.mark(&absent);
            }
        }
        let settled = self.literal(ScalarKind::Boolean, "false".into());
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, settled.slot)?;
        if let Some(queue) = queue {
            let tag = self.tag(value);
            let packet = if rejected {
                let packet = self.object_slot();
                self.load_frame_slot(&mut indices, cell.slot(), boxed, PACKET_CELL, packet)?;
                Some(packet)
            } else {
                None
            };
            // The settlement may run while a queued node is being processed.
            let node = self.object_slot();
            self.copy(queue.node, node);
            self.queue_cell_waiters(
                queue,
                cell.slot(),
                (state.slot, tag, value.payload, packet),
                boxed,
                &mut indices,
            )?;
            self.copy(node, queue.node);
        }
        // After the waiters, which read the outcome.
        if rejected {
            self.track_rejection(cell.slot())?;
        }
        self.mark(&end);
        if let Some(atomic_start) = atomic_start {
            let atomic_end = self.label();
            self.mark(&atomic_end);
            self.call.atomic_regions.push((atomic_start, atomic_end));
        }
        Ok(Value::absent(ValueType::UNDEFINED))
    }

    /// Records the adopting Promise as the outcome of an unsettled executor cell. No waiter can
    /// see the cell yet, so its waiter slot, empty after the executor's own settlement, holds it.
    fn executor_adopt(&mut self, cell: &Expr, arguments: &[Expr]) -> Result<Value> {
        let cell = self.expression(cell)?;
        let [adopter] = arguments else {
            bail!("an adoption has one Promise");
        };
        let adopter = self.expression(adopter)?;
        let mut indices = HashMap::default();
        let boxed = self.boxed_slot();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, cell.slot(), boxed, PENDING_CELL, pending)?;
        let end = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.store_frame_slot(&mut indices, cell.slot(), FIRST_WAITER_CELL, adopter.slot())?;
        let settled = self.literal(ScalarKind::Boolean, "false".into());
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, settled.slot)?;
        self.mark(&end);
        Ok(Value::absent(ValueType::UNDEFINED))
    }

    /// Whether no resolving call has settled or locked the executor cell.
    fn executor_pending(&mut self, cell: &Expr) -> Result<Value> {
        let cell = self.expression(cell)?;
        let boxed = self.boxed_slot();
        let result = self.allocate(ValueType::plain(ScalarKind::Boolean));
        self.load_frame_slot(
            &mut HashMap::default(),
            cell.slot(),
            boxed,
            PENDING_CELL,
            result.slot(),
        )?;
        Ok(result)
    }

    /// The Promise of an executor that may have adopted.
    fn executor_result(&mut self, cell: &Expr) -> Result<Value> {
        let cell = self.expression(cell)?;
        let mut indices = HashMap::default();
        let boxed = self.boxed_slot();
        let result = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        self.load_frame_slot(
            &mut indices,
            cell.slot(),
            boxed,
            FIRST_WAITER_CELL,
            result.slot(),
        )?;
        let empty = self.null_object();
        let own = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[result.slot(), empty],
            own,
        );
        let end = self.label();
        self.push(own);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.copy(cell.slot(), result.slot());
        self.mark(&end);
        Ok(result)
    }

    /// The cell of `Promise.resolve(value)` or, when `rejected`, `Promise.reject(reason)`.
    /// Lists a rejection that no Promise cell holds, to be reported as an unobserved one.
    pub(super) fn track_rejected_packet(&mut self, packet: SlotId) -> Result<()> {
        let cell = self.object_slot();
        let length = self.int32_literal(CELLS);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length.0], cell);
        let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
        let mut indices = HashMap::default();
        self.store_frame_slot(&mut indices, cell, REJECTED_CELL, truth)?;
        self.store_frame_slot(&mut indices, cell, PACKET_CELL, packet)?;
        self.track_rejection(cell)?;
        let empty = self.null_object();
        self.copy(empty, cell);
        Ok(())
    }

    pub(super) fn settled_promise(&mut self, rejected: bool, arguments: &[Value]) -> Result<Value> {
        if arguments.len() > 1 {
            return Err(crate::refusals::RuleId::PromiseSettlingRequiresAtMostOneValue.error());
        }
        let value = arguments
            .first()
            .copied()
            .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        if !rejected {
            refuse_adoption(value.ty)?;
        }
        self.new_settled_cell(rejected, value)
    }

    fn new_settled_cell(&mut self, rejected: bool, value: Value) -> Result<Value> {
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        let length = self.int32_literal(CELLS);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            cell.slot(),
        );
        let state = self.literal(ScalarKind::Boolean, rejected.to_string());
        let mut indices = HashMap::default();
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, state.slot)?;
        let settled = self.literal(ScalarKind::Boolean, "false".into());
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, settled.slot)?;
        if rejected {
            self.capture_exception(value)?;
            let packet = self.control.pending_exception.0;
            self.store_frame_slot(&mut indices, cell.slot(), PACKET_CELL, packet)?;
            // The packet belongs to the cell now; a thrown copy is made when it is awaited.
            let empty = self.null_object();
            self.copy(empty, packet);
            self.track_rejection(cell.slot())?;
        } else {
            let tag = self.tag(value);
            self.store_frame_slot(&mut indices, cell.slot(), TAG_CELL, tag)?;
            if let Some(payload) = value.payload {
                let end = self.label();
                self.branch_if_absent(value, end);
                self.store_frame_slot(&mut indices, cell.slot(), VALUE_CELL, payload)?;
                self.mark(&end);
            }
        }
        Ok(cell)
    }

    /// Reads the settled cell that `cell` evaluates to: its value, whether it is rejected, and the
    /// rejection packet.
    pub(super) fn read_settled_promise(
        &mut self,
        cell: &Expr,
        ty: ValueType,
    ) -> Result<(Value, SlotId, SlotId)> {
        let cell = self.expression(cell)?;
        self.read_settled_cell(cell, ty)
    }

    pub(super) fn read_settled_cell(
        &mut self,
        cell: Value,
        ty: ValueType,
    ) -> Result<(Value, SlotId, SlotId)> {
        require_settled(ty)?;
        // Why `undefined` is not refused: a cell kept for a `return` inside `try` starts as
        // `undefined` and is read only under the flag that its assignment sets.
        ensure!(
            cell.ty.payload == Some(PayloadKind::Builtin(BuiltinKind::Promise)) && !cell.ty.null,
            "await of a settled cell requires a present Promise"
        );
        self.observe_cell(cell.slot())?;
        let boxed = self.boxed_slot();
        let mut indices = HashMap::default();
        let rejected = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(&mut indices, cell.slot(), boxed, REJECTED_CELL, rejected)?;
        let packet = self.exception_packet_slot();
        self.load_frame_slot(&mut indices, cell.slot(), boxed, PACKET_CELL, packet)?;
        let value = self.allocate(ty);
        if let Some(tag) = value.tag {
            self.load_frame_slot(&mut indices, cell.slot(), boxed, TAG_CELL, tag)?;
        }
        if let Some(payload) = value.payload {
            let end = self.label();
            self.branch_if_absent(value, end);
            self.load_frame_slot(&mut indices, cell.slot(), boxed, VALUE_CELL, payload)?;
            self.mark(&end);
        }
        Ok((value, rejected, packet))
    }

    /// Raises the rejection of a cell that is rejected.
    fn raise_settled_promise(&mut self, rejected: SlotId, packet: SlotId) -> Result<()> {
        let end = self.label();
        self.push(rejected);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.copy(packet, self.control.pending_exception.0);
        self.raise()?;
        self.mark(&end);
        Ok(())
    }

    /// `Promise.resolve`, converting the value first when the cell holds another type.
    pub(super) fn resolved_promise(
        &mut self,
        held: &Option<ValueType>,
        arguments: &[Value],
    ) -> Result<Value> {
        match arguments {
            [value] => {
                // Why the given value and not the converted one: a cell declared `unknown` may be
                // given a number, which cannot be a thenable.
                refuse_adoption(value.ty)?;
                let value = self.held_value(*held, *value)?;
                self.new_settled_cell(false, value)
            }
            _ => self.settled_promise(false, arguments),
        }
    }

    /// `value` in the representation a cell that settles with `held` is read in.
    fn held_value(&mut self, held: Option<ValueType>, value: Value) -> Result<Value> {
        match held {
            Some(ty) if value.ty != ty => {
                let converted = self.allocate(ty);
                self.copy_value(value, converted)?;
                Ok(converted)
            }
            _ => Ok(value),
        }
    }

    /// Makes the rejection packet of a rejected cell the pending exception, for a `throw` to
    /// raise.
    pub(super) fn load_cell_reason(&mut self, cell: &Expr) -> Result<()> {
        let cell = self.expression(cell)?;
        let boxed = self.boxed_slot();
        let packet = self.control.pending_exception.0;
        self.load_frame_slot(
            &mut HashMap::default(),
            cell.slot(),
            boxed,
            PACKET_CELL,
            packet,
        )
    }

    /// The actual rejected cell's ordinary primitive reason. The resolved producer proof
    /// has established every possible payload kind; the immutable opaque and mixed boxes
    /// use the same kind code, and the common mixed reader projects the requested carrier.
    fn read_cell_packet_into(&mut self, cell: Value, packet: SlotId) -> Result<()> {
        let boxed = self.boxed_slot();
        self.load_frame_slot(
            &mut HashMap::default(),
            cell.slot(),
            boxed,
            PACKET_CELL,
            packet,
        )
    }

    pub(super) fn cell_reason_packet(&mut self, cell: Value) -> Result<Value> {
        let packet = self.allocate(ValueType::builtin(BuiltinKind::ReasonPacket));
        self.read_cell_packet_into(cell, packet.slot())?;
        Ok(packet)
    }

    pub(super) fn cell_reason_value(&mut self, cell: Value, ty: ValueType) -> Result<Value> {
        let packet = self.object_slot();
        self.read_cell_packet_into(cell, packet)?;
        self.project_reason_packet(packet, ty)
    }

    pub(super) fn reason_packet_value(&mut self, packet: Value, ty: ValueType) -> Result<Value> {
        ensure!(
            packet.ty == ValueType::builtin(BuiltinKind::ReasonPacket),
            "verified writable packet value"
        );
        if ty == ValueType::builtin(BuiltinKind::Error)
            || ty == ValueType::builtin(BuiltinKind::Promise)
        {
            let payload = self.packet_object(crate::completion::ExceptionPacket(packet.slot()));
            let projection = self.allocate(ty);
            self.copy(payload, projection.slot());
            return Ok(projection);
        }
        self.project_reason_packet(packet.slot(), ty)
    }

    fn project_reason_packet(&mut self, packet: SlotId, ty: ValueType) -> Result<Value> {
        let value = self.read_reason_box(crate::completion::ExceptionPacket(packet))?;
        if ty == ValueType::OPAQUE_NON_THENABLE {
            return Ok(Value { ty, ..value });
        }
        if ty.payload == Some(PayloadKind::Unknown) {
            return Ok(value);
        }
        let kinds = MixedKinds::pair(ScalarKind::Number, ScalarKind::String)
            .expect("ordinary primitive kinds")
            .with(ScalarKind::Boolean)
            .expect("ordinary primitive kinds");
        let domain = ValueType {
            payload: Some(PayloadKind::Mixed(kinds)),
            null: ty.null,
            undefined: ty.undefined,
        };
        self.mixed_unbox(
            Value {
                ty: domain,
                ..value
            },
            ty,
        )
    }

    /// `await cell`. A settled cell is immutable, so its value and rejection are read before the wait
    /// of one job, as the settled Promise the call would give; a rejected cell then raises its packet.
    /// A pending cell registers the job as a waiter and detaches it: the settling job queues it with
    /// the outcome, one job after the function that settles the cell finished.
    ///
    /// A cell the program reads that may be absent (an element that is not there, a key without
    /// an entry) gives `undefined`, after one job when awaited. Why the caller says who reads it:
    /// a cell the compiler holds itself starts as `undefined` too, but is read only once assigned,
    /// and must not give its readers an `undefined` result.
    pub(super) fn suspend_cell(
        &mut self,
        cell: &Expr,
        ty: ValueType,
        read: CellRead,
    ) -> Result<Value> {
        let cell = self.expression(cell)?;
        if read == CellRead::Held || !cell.ty.nullable() {
            return self.suspend_present_cell(cell, ty);
        }
        if cell.ty.payload.is_none() {
            if read == CellRead::Returned {
                return Ok(Value::absent(ValueType::UNDEFINED));
            }
            return self.suspend_value(Value::absent(ValueType::UNDEFINED));
        }
        let result = self.allocate(ty.join(ValueType::UNDEFINED)?);
        let (absent, end) = (self.label(), self.label());
        self.branch_if_absent(cell, absent);
        let value = self.suspend_present_cell(cell.present(), ty)?;
        self.copy_value(value, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        if read == CellRead::Awaited {
            self.suspend_value(Value::absent(ValueType::UNDEFINED))?;
        }
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        self.mark(&end);
        Ok(result)
    }

    fn suspend_present_cell(&mut self, cell: Value, ty: ValueType) -> Result<Value> {
        if !self.facts.pending_cells || !self.mode.outlined {
            let (value, rejected, packet) = self.read_settled_cell(cell, ty)?;
            let result = self.suspend_value(value)?;
            self.raise_settled_promise(rejected, packet)?;
            return Ok(result);
        }
        let result = self.allocate(ty);
        let boxed = self.boxed_slot();
        let mut indices = HashMap::default();
        let pending = self.temporary(ScalarKind::Boolean).slot;
        // With a slice budget a yield between the read of the flag and the registration of the
        // waiter would let the cell settle in between, and the waiter would never be queued.
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.load_frame_slot(&mut indices, cell.slot(), boxed, PENDING_CELL, pending)?;
        let settled = self.label();
        let end = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(settled));
        self.wait_for_pending_cell(cell, result, atomic_start, &mut indices)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&settled);
        let (value, rejected, packet) = self.read_settled_cell(cell, ty)?;
        let waited = self.suspend_value(value)?;
        self.copy_value(waited, result)?;
        self.raise_settled_promise(rejected, packet)?;
        self.mark(&end);
        Ok(result)
    }

    /// The await that ends an async function, whose own wait the caller of the function accounts for.
    pub(super) fn tail_cell(
        &mut self,
        cell: &Expr,
        ty: ValueType,
        read: CellRead,
    ) -> Result<Value> {
        let cell = self.expression(cell)?;
        let saved = self.mode.outlined.then(|| self.begin_awaited_settlement());
        let value = self.raise_tail_cell(cell, ty, read);
        if let Some(saved) = saved {
            self.restore_awaited_rejection(saved);
        }
        value
    }

    fn raise_tail_cell(&mut self, cell: Value, ty: ValueType, read: CellRead) -> Result<Value> {
        if read == CellRead::Held || !cell.ty.nullable() {
            let (value, rejected, packet) = self.read_settled_cell(cell, ty)?;
            self.raise_settled_promise(rejected, packet)?;
            return Ok(value);
        }
        if cell.ty.payload.is_none() {
            return Ok(Value::absent(ValueType::UNDEFINED));
        }
        let result = self.allocate(ty.join(ValueType::UNDEFINED)?);
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        let end = self.label();
        self.branch_if_absent(cell, end);
        let (value, rejected, packet) = self.read_settled_cell(cell.present(), ty)?;
        self.raise_settled_promise(rejected, packet)?;
        self.copy_value(value, result)?;
        self.mark(&end);
        Ok(result)
    }
}
