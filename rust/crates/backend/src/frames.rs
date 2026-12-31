use super::*;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(super) fn invoke(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
    ) -> Result<Option<Value>> {
        self.invoke_with_receiver(identity, arguments, None)
    }
    /// Why the views of the enclosing expression come back after an inlined body: every statement of
    /// the body clears the table, though `(table[i] ?? 0) + callee()` still holds the view of its left
    /// operand when the body is done. A view stays valid when nothing the body emitted writes the
    /// Double or the cell it stands for; a body whose writes cannot be listed restores nothing.
    fn restore_int32_views(&mut self, views: slot_views::DoubleViews, from: usize) {
        if views.is_empty() {
            return;
        }
        let Some(written) =
            frame_liveness::written_slots(&self.buffer.code[from..], &self.buffer.extern_inputs)
        else {
            return;
        };
        self.slots.views.restore(views, &written);
    }
    /// Whether a call of this sliced callee is expanded in place of its call protocol.
    pub(super) fn inlines_sliced(&self, identity: FunctionId) -> bool {
        self.facts.inlined_sliced.contains(&identity)
            && self
                .expansion_plan(identity)
                .is_some_and(inlining::Expansion::sliced_region)
    }
    fn expansion_plan(&self, identity: FunctionId) -> Option<inlining::Expansion> {
        self.call.expansion.plan(
            self.program,
            self.facts,
            inlining::CallSite {
                outlined: self.mode.outlined,
                optimize: self.optimize_number_inputs,
                slicing: self.slicing,
                caller: self.call.calls.last().copied(),
                callee: identity,
            },
        )
    }
    pub(super) fn invoke_with_receiver(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
        receiver: Option<object::ObjectHandle>,
    ) -> Result<Option<Value>> {
        let mut site_ranges = self.call.pending_site_ranges.take();
        if !self.mode.unreachable
            && let Some(requirements) = self.facts.reference_requirements.get(&identity)
        {
            // Only a parameter whose read needs a present element carries Some; a guarded read
            // that accepts absence carries None and its runtime element read checks the bound.
            for (position, minimum) in requirements.iter().enumerate() {
                if let Some(minimum) = minimum
                    && arguments
                        .get(position)
                        .is_none_or(|value| value.array_bounds.minimum_len() < *minimum)
                {
                    self.admit(ProofRule::ReferenceMinimumLength, false, || {
                        format!(
                            "reference array argument does not satisfy minimum length {minimum}"
                        )
                    })?;
                }
            }
        }
        let mut arguments = arguments;
        let parameter_types: Vec<_> = self.methods[&identity]
            .parameters
            .iter()
            .map(|p| (p.binding, p.ty))
            .collect();
        for (value, (binding, expected)) in arguments.iter_mut().zip(parameter_types) {
            // Establish the checked parameter's scalar storage before argument
            // facts, merged callable contracts or outlined frames consume it.
            // This is the same conversion an ordinary slot copy would apply.
            let before = value.ty;
            *value =
                self.escape_scalar_storage(*value, store_fit::ScalarStorage::Slot(expected))?;
            // A caller range was proved for the argument's former carrier.
            // Keep the other parameters' site facts, not a stale range kind
            // for the one whose representation actually changed.
            if before != value.ty
                && let Some((function, ranges)) = &mut site_ranges
                && *function == identity
            {
                ranges.remove(&binding);
            }
            if expected.is_opaque() {
                let storage = self.allocate(expected);
                if matches!(value.ty.payload, Some(PayloadKind::Builtin(_))) {
                    // The carrier is allocated as Unknown, so it is not an Error slot by type, yet
                    // it holds the Error across an await until the drain clears it.
                    self.slots.error_values.extend(storage.payload);
                }
                self.copy_value(*value, storage)?;
                *value = storage;
            }
        }
        self.prepare_recursive_arguments(identity, &mut arguments)?;
        if let Some(expansion) = self.expansion_plan(identity) {
            self.call.expansion.enter(expansion);
            let tail_caller = self.call.tail_caller.take();
            let ranges = site_ranges.filter(|(function, _)| *function == identity);
            let ranged = ranges.is_some();
            self.call.site_ranges.extend(ranges);
            let outer_views = self.slots.views.clone();
            let start = self.buffer.code.len();
            let outer_owner = self.call.region_owner;
            if expansion.sliced_region() && outer_owner.is_none() {
                self.call.region_owner = self.call.calls.last().copied();
            }
            let result =
                self.expand_function_into(identity, arguments, receiver, None, false, true);
            self.call.region_owner = outer_owner;
            self.restore_int32_views(outer_views, start);
            if ranged {
                self.call.site_ranges.pop();
            }
            self.call.tail_caller = tail_caller;
            self.call.expansion.leave();
            return result;
        }
        if self.mode.outlined {
            return self.invoke_outlined(identity, arguments, receiver);
        }
        self.analyze_call(identity, arguments, receiver)
    }
    /// The storage facts of a caller's arguments that hold for every turn of a recursive callee.
    fn prepare_recursive_arguments(
        &mut self,
        identity: FunctionId,
        arguments: &mut [Value],
    ) -> Result<()> {
        // Recursive calls discard caller-dependent bounds. Only an independent
        // all-origin Sparse capability survives a cycle; never a selected caller.
        if self.facts.call_graph.recursive(identity) {
            for (value, parameter) in arguments
                .iter_mut()
                .zip(&self.methods[&identity].parameters)
            {
                self.require_erased_array_density(*value)?;
                value.array_bounds = ArrayBounds::UNKNOWN;
                value.array_density = if self.facts.array_layout.sparse_parameter(parameter.binding)
                {
                    ArrayDensity::Sparse
                } else if self.facts.array_layout.lean_binding(parameter.binding) {
                    // Why a flag-free label survives the cycle: the component of the
                    // parameter holds no hole whichever call reaches it.
                    let relabelled = self.layout_density(*value, true, false, None)?;
                    // Why Unknown when nothing relabelled it: a shared recursive frame must not
                    // keep a caller's label.
                    if relabelled.array_density == ArrayDensity::Dense {
                        ArrayDensity::Dense
                    } else {
                        ArrayDensity::Unknown
                    }
                } else {
                    ArrayDensity::Unknown
                };
            }
        }
        Ok(())
    }

    /// A call to the shared frame of a function: arguments in, jump, result and exception out.
    fn invoke_outlined(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
        receiver: Option<object::ObjectHandle>,
    ) -> Result<Option<Value>> {
        let frame = self.call.frames[&identity].clone();
        let tail_caller = self.call.tail_caller.filter(|caller| {
            self.optimize_number_inputs
                && !self.program.sliced_callees.contains(&identity)
                && self.control.handlers.is_empty()
                && self.control.finalizers.is_empty()
                && [*caller, identity].iter().all(|id| {
                    self.methods[id].kind != CallableKind::Constructor
                        && matches!(self.methods[id].return_kind, ReturnKind::Void)
                        && !self.facts.exceptions.escapes(*id)
                })
        });
        // Why not for a callee that can suspend: its frame operations would stay open across the
        // suspension, and the frame stack is one for every activation.
        let saved = self
            .call
            .calls
            .last()
            .copied()
            .filter(|caller| self.facts.call_graph.saves(*caller, identity))
            .or_else(|| {
                (!(self.slicing && self.facts.suspending_functions.contains(&identity))
                    && self.facts.call_graph.may_reenter(identity))
                .then(|| self.reentry_owner())
                .flatten()
            });
        let save_marker = saved.filter(|_| tail_caller.is_some()).map(|_| {
            let marker = self.label();
            self.mark(&marker);
            marker
        });
        if let Some(caller) = saved {
            self.buffer.code.push(Instruction::SaveFrame(caller));
        }
        ensure!(
            arguments.len() <= frame.arguments.len(),
            "method argument count mismatch"
        );
        // Why one move for all of them: a function that calls itself reads its arguments from the
        // frame it writes them to, so a cell written for one parameter can be the source of another.
        let destinations: HashSet<SlotId> = frame
            .arguments
            .iter()
            .flat_map(|value| [value.payload, value.tag])
            .flatten()
            .chain(frame.receiver.map(|receiver| receiver.slot))
            .chain(frame.int32_arguments.iter().copied().flatten())
            .collect();
        let writes = frame.arguments.len() + usize::from(frame.receiver.is_some());
        self.parallel_move(&destinations, writes, |emitter, index| {
            match frame.arguments.get(index) {
                Some(destination) => emitter.pass_argument(
                    arguments.get(index).copied(),
                    *destination,
                    frame.argument_storage[index],
                    frame.int32_arguments.get(index).copied().flatten(),
                ),
                None => emitter.pass_receiver(receiver, frame.receiver),
            }
        })?;
        let continuation = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: continuation,
        });
        let address_copy = tail_caller.map(|_| {
            let marker = self.label();
            self.mark(&marker);
            marker
        });
        self.copy(address, frame.return_address);
        self.buffer.code.push(Instruction::Jump(frame.label));
        self.mark(&continuation);
        let may_throw = self.facts.exceptions.escapes(identity);
        let status = if may_throw {
            let status = self.temporary(ScalarKind::Boolean).slot;
            if saved.is_some() {
                self.slots.stack_scratch.insert(status);
            }
            self.copy(frame.thrown, status);
            Some(status)
        } else {
            None
        };
        let thrown_packet = if may_throw {
            let packet = self.exception_packet_slot();
            if saved.is_some() {
                self.slots.stack_scratch.insert(packet);
            }
            self.copy(frame.exception_packet.0, packet);
            let empty = self.null_object();
            self.copy(empty, frame.exception_packet.0);
            Some(packet)
        } else {
            None
        };
        let result = frame.result.map(|source| {
            let mut result = self.allocate(source.ty);
            result.array_bounds = source.array_bounds;
            result.array_density = source.array_density;
            result
        });
        let mut source = frame.result;
        let mut restore_marker = None;
        if let Some(caller) = saved {
            if let Some(value) = source {
                // A self-frame restore overwrites its result slot. Snapshot
                // only a normal result; an exceptional result is uninitialized.
                let mut hold = self.allocate(value.ty);
                hold.array_bounds = value.array_bounds;
                hold.array_density = value.array_density;
                self.slots.stack_scratch.extend(hold.payload);
                self.slots.stack_scratch.extend(hold.tag);
                let after = self.label();
                if let Some(status) = status {
                    let normal = self.label();
                    self.push(status);
                    self.buffer.code.push(Instruction::JumpIfFalse(normal));
                    self.buffer.code.push(Instruction::Jump(after));
                    self.mark(&normal);
                }
                self.copy_value(value, hold)?;
                self.mark(&after);
                source = Some(hold);
            }
            if tail_caller.is_some() {
                let marker = self.label();
                self.mark(&marker);
                restore_marker = Some(marker);
            }
            self.buffer.code.push(Instruction::RestoreFrame(caller));
        }
        if let Some(status) = status {
            let normal = self.label();
            self.push(status);
            self.buffer.code.push(Instruction::JumpIfFalse(normal));
            self.copy(
                thrown_packet.expect("throw packet"),
                self.control.pending_exception.0,
            );
            let empty = self.null_object();
            self.copy(empty, thrown_packet.expect("throw packet"));
            self.raise()?;
            self.mark(&normal);
        }
        if let (Some(source), Some(result)) = (source, result) {
            self.copy_value(source, result)?;
            self.slots.snapshot_slots.extend(result.payload);
            self.slots.snapshot_slots.extend(result.tag);
        }
        if let Some(caller) = tail_caller {
            self.call.tail_calls.push(tail_calls::Site {
                caller,
                caller_return: self.call.frames[&caller].return_address,
                continuation,
                continuation_address: address,
                address_copy: address_copy.expect("tail transport marker"),
                save: save_marker,
                restore: restore_marker,
            });
        }
        Ok(result)
    }
    /// Writes one argument into the parameter cells of the callee: one write of the parallel move
    /// that passes the arguments of a call.
    fn pass_argument(
        &mut self,
        argument: Option<Value>,
        destination: Value,
        storage: call_analysis::FrameArrayStorage,
        int32_cell: Option<SlotId>,
    ) -> Result<()> {
        let mut source = argument.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        let Some(density) =
            storage.passed_density(&source, destination.ty, self.mode.uncalled_root)
        else {
            return Ok(());
        };
        source.array_density = density;
        self.copy_value(source, destination)?;
        if let Some(cell) = int32_cell
            && let Ok(number) = source.plain()
            && number.kind == ScalarKind::Number
        {
            // Why the conversion goes straight into the frame cell when nothing yet holds
            // the Int32: the callee used to convert the Double itself, and a conversion
            // plus a copy would cost more than that.
            self.byte_int32_view(number);
            if self.int32_source(number).is_some() || self.slot_constant(number.slot).is_some() {
                let value = self.proven_bounded_int32(number);
                self.copy(value.0, cell);
            } else {
                let before = self.buffer.code.len();
                self.abi_extern(KnownExtern::DoubleToInt.signature(), &[number.slot], cell);
                self.mark_narrowing_infallible(before);
            }
        }
        Ok(())
    }
    /// Writes the receiver of a method call, the last write of the move that passes the arguments.
    fn pass_receiver(
        &mut self,
        receiver: Option<object::ObjectHandle>,
        destination: Option<object::ObjectHandle>,
    ) -> Result<()> {
        if let Some(destination) = destination {
            let source =
                receiver.ok_or_else(|| anyhow::anyhow!("missing object method receiver"))?;
            // A fixed object's fields are reached through its class, not through the handle.
            if self.fixed_object(source).is_none() {
                self.copy(source.slot, destination.slot);
            }
        }
        Ok(())
    }
    /// Whether a call of `callee` made here can start code that uses the running frame again: by
    /// recursion, or by an event it raises that enters this behaviour again. What must survive
    /// the call then belongs to the frame, not to a scratch cell.
    pub(super) fn call_may_start_again(&self, callee: FunctionId) -> bool {
        self.facts.call_graph.recursive(callee)
            || (self.facts.call_graph.may_reenter(callee) && self.reentry_owner().is_some())
    }
    /// The function whose frame an event could overwrite here: the one this code is emitted into,
    /// which callees are expanded into, if an event can reach it again.
    fn reentry_owner(&self) -> Option<FunctionId> {
        self.call
            .calls
            .first()
            .copied()
            .filter(|owner| self.facts.call_graph.reenterable(*owner))
    }
    /// Emits an engine call that may run an event of this program before it returns, with the
    /// running frame saved around it. `emit` answers the cells the call writes: they are held
    /// outside the frame across the restore, which would otherwise put their old values back.
    pub(super) fn around_reentry<const N: usize>(
        &mut self,
        runs_no_program_code: bool,
        emit: impl FnOnce(&mut Self) -> [SlotId; N],
    ) -> [SlotId; N] {
        let Some(owner) = self.reentry_owner().filter(|_| !runs_no_program_code) else {
            return emit(self);
        };
        self.buffer.code.push(Instruction::SaveFrame(owner));
        let outputs = emit(self);
        let held = outputs.map(|output| {
            let held = SlotId(self.buffer.heap.len());
            let ty = self.buffer.heap[output.0].ty.clone();
            self.buffer.heap.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__held_output_{}", held.0),
                ty,
                initializer: None,
            });
            self.slots.stack_scratch.insert(held);
            self.copy(output, held);
            held
        });
        self.buffer.code.push(Instruction::RestoreFrame(owner));
        for (held, output) in held.into_iter().zip(outputs) {
            self.copy(held, output);
        }
        outputs
    }
    pub(super) fn address_slot(&mut self) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__return_address_{}", slot.0),
            ty: "SystemUInt32".into(),
            initializer: Some("0".into()),
        });
        slot
    }
    pub(super) fn prepare_frames(
        &mut self,
        plans: Vec<(FunctionId, call_analysis::FramePlan)>,
    ) -> Result<Vec<call_analysis::FrameBodyPlan>> {
        let mut bodies = Vec::with_capacity(plans.len());
        for (id, plan) in plans {
            let heap_start = self.buffer.heap.len();
            let (arguments, argument_storage): (Vec<_>, Vec<_>) = plan
                .arguments
                .into_iter()
                .map(|argument| (self.frame_argument(&argument), argument.storage))
                .unzip();
            let int32_arguments = self.methods[&id]
                .parameters
                .iter()
                .map(|parameter| {
                    self.int32_frame_parameter(id, parameter)
                        .then(|| self.int32_temporary().0)
                })
                .collect();
            let result = plan.result.map(|value| self.stored(value));
            let receiver = self.frame_receiver(&self.program.functions[&id]);
            let frame = CallFrame {
                label: self.label(),
                arguments,
                argument_storage: argument_storage.into(),
                int32_arguments,
                result,
                receiver,
                return_address: self.address_slot(),
                thrown: self.temporary(ScalarKind::Boolean).slot,
                exception_packet: completion::ExceptionPacket(self.exception_packet_slot()),
            };
            self.call.frame_slots.insert(
                id,
                (heap_start..self.buffer.heap.len()).map(SlotId).collect(),
            );
            self.call.frames.insert(id, frame);
            bodies.extend(plan.body);
        }
        Ok(bodies)
    }
    /// Binds each parameter of the function being expanded in the scope on top of the stack.
    fn bind_parameters(
        &mut self,
        identity: FunctionId,
        method: &Function,
        arguments: &[Value],
        bind_frame_arguments: bool,
        has_loop: bool,
        entry_lengths: &mut Vec<(BindingId, Value)>,
    ) -> Result<()> {
        for (index, parameter) in method.parameters.iter().enumerate() {
            let incoming = arguments.get(index).copied();
            let value = match &parameter.initialization {
                ParameterInit::Required => incoming.ok_or_else(|| {
                    anyhow::anyhow!("required argument {} is missing", parameter.name)
                })?,
                ParameterInit::Optional => {
                    incoming.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED))
                }
                ParameterInit::Default(expression) => self.default_parameter(
                    incoming.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED)),
                    expression,
                    parameter.ty,
                )?,
            };
            let storage_type = nullable::parameter_storage(parameter.ty, value.ty)?;
            let reuse = bind_frame_arguments
                && self.optimize_number_inputs
                && matches!(parameter.initialization, ParameterInit::Required)
                && value.ty == storage_type
                && !storage_type.is_opaque();
            let mut storage = if reuse {
                value
            } else {
                self.allocate(storage_type)
            };
            storage.array_bounds = ArrayBounds::UNKNOWN;
            storage.array_density = value.array_density;
            if parameter.stable_reference {
                storage.array_bounds = value.array_bounds;
            }
            if !reuse {
                self.copy_value(value, storage)?;
            }
            if !bind_frame_arguments {
                self.int32_shadow(
                    &Binding {
                        id: parameter.binding,
                        name: parameter.name.clone(),
                        declared: parameter.ty,
                        mutable: true,
                        generated: false,
                        label_jump_flag: false,
                    },
                    value,
                    None,
                )?;
            }
            let mut place = StoragePlace {
                value: storage,
                mutable: true,
                stable_reference: parameter.stable_reference,
                known_number: None,
            };
            if !method.is_async && !self.facts.suspending_functions.contains(&identity) {
                match self.int32_parameter_cell(parameter, value)? {
                    Some(cell) => place = cell,
                    None => match self.int32_wrapping_parameter_cell(parameter, value)? {
                        Some(cell) => place = cell,
                        None => {
                            let passed = bind_frame_arguments
                                .then(|| self.call.frames.get(&identity))
                                .flatten()
                                .and_then(|frame| frame.int32_arguments.get(index))
                                .copied()
                                .flatten();
                            match passed {
                                Some(cell) => {
                                    self.census("int32_parameters", "parameter", "Int32Shadow");
                                    self.int32_shadows.insert(parameter.binding, cell);
                                }
                                None => self.int32_parameter_shadow(parameter.binding, value)?,
                            }
                        }
                    },
                }
                self.int64_parameter_shadow(parameter.binding, value)?;
                if has_loop
                    && typed_array::present_typed_array(storage)
                    && !self.facts.assigned_locals.contains(&parameter.binding)
                {
                    entry_lengths.push((parameter.binding, storage));
                }
            }
            if parameter.ty == ValueType::plain(ScalarKind::Number)
                && place.value.ty == ValueType::plain(ScalarKind::Number)
                && !self.int32_shadows.contains_key(&parameter.binding)
                && !self.uint32_shadows.contains_key(&parameter.binding)
            {
                self.census("none", "parameter", "Double");
            }
            self.control
                .scopes
                .last_mut()
                .unwrap()
                .insert(parameter.binding, Some(place));
        }
        Ok(())
    }
    pub(super) fn expand_function(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
        receiver: Option<object::ObjectHandle>,
    ) -> Result<Option<Value>> {
        self.expand_function_into(identity, arguments, receiver, None, false, false)
    }
    pub(super) fn expand_function_into(
        &mut self,
        identity: FunctionId,
        arguments: Vec<Value>,
        receiver: Option<object::ObjectHandle>,
        return_storage: Option<Value>,
        bind_frame_arguments: bool,
        inline: bool,
    ) -> Result<Option<Value>> {
        debug_assert!(
            !self.call.calls.contains(&identity),
            "call analysis defers a recursive call before expanding it"
        );
        // Why not an authored rule: every lowered call target is a FunctionId in the program's
        // function table, so a missing identity is an internal table defect.
        let method = self.methods.get(&identity).ok_or_else(|| {
            anyhow::anyhow!("call target is not a supported method in this class")
        })?;
        ensure!(
            arguments.len() <= method.parameters.len(),
            "method argument count mismatch"
        );
        if !self.mode.unreachable {
            self.call.invoked.insert(identity);
        }
        // Why the settled frame reads the shared facts too: it is analysed as it is emitted, with the
        // facts that hold for all its calls, which the joined argument contracts do not carry.
        let analysis = if self.mode.outlined || self.settles_frames() {
            Arc::new(
                self.facts
                    .shared_proofs
                    .get(&identity)
                    .cloned()
                    .unwrap_or_default(),
            )
        } else {
            let facts: Vec<_> = arguments
                .iter()
                .map(|value| self.argument_fact(*value))
                .collect();
            self.facts.proofs.lock().unwrap().analyze(identity, &facts)
        };
        self.proof.frames.push(analysis);
        let mut parameters = Scope::default();
        for parameter in &method.parameters {
            parameters.insert(parameter.binding, None);
        }
        // Why a scope of its own below the parameters: a field initializer runs before they exist
        // and may read one of these locals as well.
        let mut held = Scope::default();
        for local in &method.default_locals {
            let storage = self.allocate(local.declared);
            held.insert(
                local.id,
                Some(StoragePlace {
                    value: storage,
                    mutable: true,
                    stable_reference: false,
                    known_number: None,
                }),
            );
        }
        let output = match method.return_kind {
            ReturnKind::Void => None,
            ReturnKind::Value(kind) => {
                // Why not an authored rule: lowering terminates every non-void callable with a
                // return, throw or independently verified path end.
                ensure!(
                    kind.accepts(ValueType::UNDEFINED)
                        || definitely_returns(&method.body.statements),
                    "value-returning callable may fall through without returning a value"
                );
                let output = return_storage.unwrap_or_else(|| {
                    let mut output = self.allocate(kind);
                    if self.facts.array_layout.sparse_host_result(identity) {
                        output.array_density = ArrayDensity::Sparse;
                    }
                    output
                });
                if kind.accepts(ValueType::UNDEFINED) {
                    self.copy_value(Value::absent(ValueType::UNDEFINED), output)?;
                }
                Some(output)
            }
        };
        // A method cannot capture the caller's local bindings.
        let caller_scopes = std::mem::take(&mut self.control.scopes);
        let caller_breakables = std::mem::take(&mut self.control.breakables);
        let caller_handlers = std::mem::take(&mut self.control.handlers);
        let caller_finalizers = std::mem::take(&mut self.control.finalizers);
        let caller_packet_scopes = std::mem::take(&mut self.control.packet_scopes);
        let caller_live_map_loops = std::mem::take(&mut self.control.live_map_loops);
        let caller_map_walks = std::mem::take(&mut self.control.map_walks);
        let caller_promise_return = self.control.promise_return.take();
        let end = self.label();
        let exceptional = self.label();
        let caller_exception_exit = self.control.exception_exit.replace(Destination {
            label: exceptional,
            depth: 0,
            packet_depth: 0,
            walks: 0,
            exception: false,
        });
        let thrown = if self.mode.outlined {
            self.call.frames[&identity].thrown
        } else {
            self.temporary(ScalarKind::Boolean).slot
        };
        let may_throw = !self.optimize_number_inputs || self.facts.exceptions.escapes(identity);
        if may_throw && !inline {
            let success = self.literal(ScalarKind::Boolean, "false".into());
            self.copy(success.slot, thrown);
        }
        self.call.calls.push(identity);
        let caller_receiver = std::mem::replace(&mut self.storage.object_receiver, receiver);
        let caller_held_receiver = self.storage.held_receiver.take();
        let constructed_shape = self
            .objects
            .constructors
            .iter()
            .find_map(|(shape, constructor)| (*constructor == identity).then_some(*shape));
        let readiness = constructed_shape.map(|_| object::Readiness {
            constructor: identity,
            initialized: HashSet::default(),
            published: false,
            body_started: false,
            in_field_initializer: false,
            flow: None,
            live: true,
            required: method
                .object_fields
                .as_ref()
                .expect("constructor fields")
                .iter()
                .map(|field| field.ty)
                .collect(),
        });
        let caller_readiness = std::mem::replace(&mut self.storage.readiness, readiness);
        self.call.returns.push(ReturnFrame {
            end,
            result: output,
            array_bounds: None,
            array_density: None,
            int32: ReturnInt32::Unseen,
        });
        // Why only a function with a loop: the length is read once at entry, and a function that
        // reads an element once would pay that read without saving any.
        let has_loop = self
            .facts
            .index
            .loops_in(self.facts.index.stmts_span(&method.body.statements));
        let mut entry_lengths = Vec::new();
        let mut string_tested = Vec::new();
        let result: Result<_> = (|| {
            self.control.scopes.push(held);
            if let Some(fields) = &method.object_fields {
                self.initialize_object(identity, fields)?;
            }
            self.control.scopes.push(parameters);
            self.bind_parameters(
                identity,
                method,
                &arguments,
                bind_frame_arguments,
                has_loop,
                &mut entry_lengths,
            )?;
            let end = self.start_constructor_body(method);
            self.control.deferred_lengths = entry_lengths;
            string_tested = self.string_parameter_tests(method)?;
            self.block(&method.body)?;
            self.end_constructor_body(end);
            Ok(())
        })();
        for parameter in &method.parameters {
            self.int32_shadows.remove(&parameter.binding);
            self.uint32_shadows.remove(&parameter.binding);
            self.int64_shadows.remove(&parameter.binding);
        }
        self.string_tests
            .retain(|(binding, _, _), _| !string_tested.contains(binding));
        let constructed: Result<Option<Value>> = (|| {
            if let Some(shape) = constructed_shape {
                self.storage.readiness.as_ref().unwrap().complete()?;
                Ok(Some(self.completed_constructed_object(shape)?))
            } else {
                Ok(None)
            }
        })();
        self.storage.readiness = caller_readiness;
        let returned_frame = self.call.returns.pop().unwrap();
        let returned_bounds = returned_frame.array_bounds;
        self.proof.frames.pop();
        self.call.calls.pop();
        self.control.scopes = caller_scopes;
        self.control.breakables = caller_breakables;
        self.control.handlers = caller_handlers;
        self.control.finalizers = caller_finalizers;
        self.control.packet_scopes = caller_packet_scopes;
        self.control.live_map_loops = caller_live_map_loops;
        self.control.map_walks = caller_map_walks;
        self.control.promise_return = caller_promise_return;
        self.control.exception_exit = caller_exception_exit;
        self.storage.object_receiver = caller_receiver;
        self.storage.held_receiver = caller_held_receiver;
        result?;
        self.mark(&end);
        if may_throw {
            let done = self.label();
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&exceptional);
            if inline {
                // Why a raise here instead of a flag for the caller to test: the caller's own
                // handlers are back in place, so the packet goes straight to where it would have
                // gone from a throw written at the call site, and the normal path pays nothing.
                self.raise()?;
            } else {
                let failure = self.literal(ScalarKind::Boolean, "true".into());
                self.copy(failure.slot, thrown);
                if self.mode.outlined {
                    self.copy(
                        self.control.pending_exception.0,
                        self.call.frames[&identity].exception_packet.0,
                    );
                }
            }
            self.mark(&done);
        } else {
            self.mark(&exceptional);
        }
        if let Some(value) = constructed? {
            return Ok(Some(value));
        }
        if let (ReturnInt32::Cell(cell), Some(Ok(number))) =
            (returned_frame.int32, output.map(|value| value.plain()))
            && number.kind == ScalarKind::Number
        {
            self.slots.views.record_int32(number.slot, cell);
        }
        Ok(output.map(|mut value| {
            value.array_bounds = returned_bounds.unwrap_or(ArrayBounds::UNKNOWN);
            value.array_density = returned_frame
                .array_density
                .unwrap_or(ArrayDensity::Unknown);
            value
        }))
    }
}
