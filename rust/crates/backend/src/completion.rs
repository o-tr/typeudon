//! Abrupt control crosses only the finalizers enclosing its destination.
//! Each finalizer body is emitted once; an address selects the saved completion.
use super::*;
use crate::template::PLAIN_OBJECT_TEXT;
use typeudon_externs::KnownExtern;
use typeudon_externs::{Element, Scalar};

#[derive(Clone, Copy)]
pub(super) struct ExceptionPacket(pub(super) SlotId);

#[derive(Clone, Copy)]
pub(super) struct Destination {
    pub(super) label: LabelId,
    pub(super) depth: usize,
    pub(super) packet_depth: usize,
    /// How many of the function's `map_walks` stay open at this destination.
    pub(super) walks: usize,
    pub(super) exception: bool,
}
#[derive(Clone)]
struct Resume {
    label: LabelId,
    destination: Destination,
    returned: Option<Value>,
}
#[derive(Clone)]
pub(super) struct Finalizer {
    entry: LabelId,
    resume_address: SlotId,
    returned: Option<Value>,
    packet: ExceptionPacket,
    packet_depth: usize,
    walks: usize,
    resumes: Vec<Resume>,
}
/// The kind of value a packet carries, in its cell 3: what a catch needs to print it.
const THROWN_ERROR: i32 = 0;
const THROWN_STRING: i32 = 1;
const THROWN_NUMBER: i32 = 2;
const THROWN_BOOLEAN: i32 = 3;
/// Only null or undefined, which the tag cell tells apart.
const THROWN_ABSENT: i32 = 4;
/// An object of the project whose text is `[object Object]`.
const THROWN_PLAIN_OBJECT: i32 = 5;
const THROWN_OTHER: i32 = 255;
/// The cells of the box of an `unknown` Error: payload, `JsKind` and nothing, the length being the mark.
pub(super) const ERROR_BOX_CELLS: i32 = 3;
const EVENT_RECEIVER: &str = "VRCUdonCommonInterfacesIUdonEventReceiver";

impl Emitter<'_> {
    /// After `SendCustomEvent` on another behaviour: an abrupt completion of the callee is this
    /// program's own throw of the same packet, so the caller's entry completes as Node's does
    /// whatever was thrown. The caller consumes what it reads, by writing the callee's completion
    /// kind back to normal: the cells belong to the behaviour, and a nested entry into a callee
    /// that is still running would otherwise return to its own caller with a throw recorded.
    /// The exported packet is an untyped transport: propagating it does not authenticate a JS
    /// kind, so a caller catch still needs its own closed throw proof.
    pub(super) fn propagate_completion(&mut self, behaviour: Value) -> Result<Value> {
        let handle = behaviour.slot();
        let get = typeudon_externs::signature(
            EVENT_RECEIVER,
            "GetProgramVariable",
            &["SystemString"],
            "SystemObject",
        );
        let set = typeudon_externs::signature(
            EVENT_RECEIVER,
            "SetProgramVariable",
            &["SystemString", "SystemObject"],
            "SystemVoid",
        );
        let kind_name = self.literal(ScalarKind::String, "__typeudon_completion_kind".into());
        let kind = self.int32_temporary().0;
        self.abi_extern(&get, &[handle, kind_name.slot], kind);
        let normal = self.int32_literal(0);
        let is_normal = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntEq.signature(), &[kind, normal.0], is_normal);
        let abrupt = self.label();
        let done = self.label();
        self.push(is_normal);
        self.buffer.code.push(Instruction::JumpIfFalse(abrupt));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&abrupt);
        let packet_name = self.literal(ScalarKind::String, "__typeudon_exception_packet".into());
        let packet = self.exception_packet_slot();
        self.abi_extern(&get, &[handle, packet_name.slot], packet);
        self.abi_void(&set, &[handle, kind_name.slot, normal.0]);
        self.copy(packet, self.control.pending_exception.0);
        self.raise()?;
        self.mark(&done);
        Ok(Value::absent(ValueType::UNDEFINED))
    }
    pub(super) fn exception_packet_slot(&mut self) -> SlotId {
        let slot = self.object_slot();
        self.slots.exception_packet_temps.insert(slot);
        slot
    }
    pub(super) fn raise(&mut self) -> Result<()> {
        let destination = self
            .control
            .handlers
            .last()
            .copied()
            .or(self.control.exception_exit)
            .ok_or_else(|| anyhow::anyhow!("language exception has no callable destination"))?;
        self.complete(
            Destination {
                exception: true,
                ..destination
            },
            None,
        )
    }

    pub(super) fn destination(&self, label: LabelId) -> Destination {
        Destination {
            label,
            depth: self.control.finalizers.len(),
            walks: self.control.map_walks.len(),
            packet_depth: self.control.packet_scopes.len(),
            exception: false,
        }
    }
    pub(super) fn complete(
        &mut self,
        destination: Destination,
        returned: Option<Value>,
    ) -> Result<()> {
        let packet_depth = if self.control.finalizers.len() > destination.depth {
            self.control
                .finalizers
                .last()
                .expect("crossed finalizer")
                .packet_depth
        } else {
            destination.packet_depth
        };
        let leaving: Vec<_> = self.control.packet_scopes[packet_depth..].to_vec();
        if !leaving.is_empty() {
            let empty = self.null_object();
            if !destination.exception {
                self.copy(empty, self.control.pending_exception.0);
            }
            for scope in leaving {
                self.copy(empty, scope.0);
            }
        }
        let walks = if self.control.finalizers.len() > destination.depth {
            self.control
                .finalizers
                .last()
                .expect("crossed finalizer")
                .walks
        } else {
            destination.walks
        };
        let left = self
            .control
            .map_walks
            .get(walks..)
            .unwrap_or_default()
            .to_vec();
        self.close_map_walks(&left);
        if self.control.finalizers.len() > destination.depth {
            let resume = self.label();
            let address = self.address_slot();
            self.buffer.relocations.push(instruction::LabelAddress {
                slot: address,
                label: resume,
            });
            let frame = self.control.finalizers.last().expect("crossed finalizer");
            let (entry, resume_address, saved_return, packet) = (
                frame.entry,
                frame.resume_address,
                frame.returned,
                frame.packet,
            );
            self.copy(self.control.pending_exception.0, packet.0);
            if let Some(value) = returned {
                self.copy_value(value, saved_return.expect("return snapshot type"))?;
            }
            self.copy(address, resume_address);
            self.control
                .finalizers
                .last_mut()
                .unwrap()
                .resumes
                .push(Resume {
                    label: resume,
                    destination,
                    returned: returned.and(saved_return),
                });
            self.buffer.code.push(Instruction::Jump(entry));
        } else {
            if let Some(value) = returned {
                let output = self
                    .call
                    .returns
                    .last()
                    .and_then(|frame| frame.result)
                    .ok_or_else(|| anyhow::anyhow!("return destination has no value slot"))?;
                self.copy_value(value, output)?;
            }
            self.buffer.code.push(Instruction::Jump(destination.label));
        }
        Ok(())
    }
    pub(super) fn try_statement(
        &mut self,
        body: &Block,
        catch: Option<&Block>,
        catch_binding: Option<CatchId>,
        finalizer: Option<&Block>,
    ) -> Result<()> {
        let end = self.label();
        let destination = self.destination(end);
        if finalizer.is_some() {
            let entry = self.label();
            let resume_address = self.address_slot();
            let returned = self
                .call
                .returns
                .last()
                .and_then(|frame| frame.result)
                .map(|value| self.allocate(value.ty));
            let packet = ExceptionPacket(self.exception_packet_slot());
            self.control.finalizers.push(Finalizer {
                entry,
                resume_address,
                returned,
                packet,
                packet_depth: self.control.packet_scopes.len(),
                walks: self.control.map_walks.len(),
                resumes: vec![],
            });
        }
        let handler = catch.map(|_| self.label());
        if let Some(handler) = handler {
            self.control.handlers.push(self.destination(handler));
        }
        let body_result = self.block(body);
        if handler.is_some() {
            self.control.handlers.pop();
        }
        body_result?;
        self.complete(destination, None)?;
        if let (Some(handler), Some(catch)) = (handler, catch) {
            self.mark(&handler);
            let saved = if let Some(binding) = catch_binding {
                let packet = ExceptionPacket(self.exception_packet_slot());
                self.copy(self.control.pending_exception.0, packet.0);
                self.control.packet_scopes.push(packet);
                Some((
                    binding,
                    self.control.caught_exceptions.insert(binding, packet),
                ))
            } else {
                None
            };
            let empty = self.null_object();
            self.copy(empty, self.control.pending_exception.0);
            self.block(catch)?;
            self.complete(destination, None)?;
            if let Some((binding, previous)) = saved {
                self.control.packet_scopes.pop();
                if let Some(previous) = previous {
                    self.control.caught_exceptions.insert(binding, previous);
                } else {
                    self.control.caught_exceptions.remove(&binding);
                }
            }
        }
        if let Some(finalizer) = finalizer {
            // Removing this frame makes abrupt finalizer completion override,
            // rather than re-enter, the pending completion. Outer snapshots stay
            // intact if an inner return is itself cancelled by a local break.
            let frame = self.control.finalizers.pop().expect("finalizer frame");
            self.mark(&frame.entry);
            self.control.packet_scopes.push(frame.packet);
            self.block(finalizer)?;
            self.control.packet_scopes.pop();
            self.buffer
                .code
                .push(Instruction::JumpIndirect(frame.resume_address));
            for resume in frame.resumes {
                self.mark(&resume.label);
                self.copy(frame.packet.0, self.control.pending_exception.0);
                let empty = self.null_object();
                self.copy(empty, frame.packet.0);
                self.complete(resume.destination, resume.returned)?;
            }
        }
        self.mark(&end);
        Ok(())
    }
}

impl Emitter<'_> {
    pub(super) fn capture_exception(&mut self, value: Value) -> Result<()> {
        if value.ty == ValueType::builtin(BuiltinKind::ReasonPacket) {
            self.copy(value.slot(), self.control.pending_exception.0);
            return Ok(());
        }
        self.store_exception_value(value, self.control.pending_exception)
    }

    pub(super) fn reason_packet_pack(&mut self, value: Value, ty: ValueType) -> Result<Value> {
        let value = if value.ty == ty {
            value
        } else {
            let stored = self.allocate(ty);
            self.copy_value(value, stored)?;
            stored
        };
        let packet = self.pack_exception_value(value)?;
        let result = self.allocate(ValueType::builtin(BuiltinKind::ReasonPacket));
        self.copy(packet.0, result.slot());
        let empty = self.null_object();
        self.copy(empty, packet.0);
        Ok(result)
    }

    /// Actual object of a packet whose current discriminator has been
    /// proved by its consumer. It is the original object, not its opaque box.
    pub(super) fn packet_object(&mut self, packet: ExceptionPacket) -> SlotId {
        self.error_packet_object(packet.0, 1)
    }

    /// An exact class projection authenticated by the resolved catch-origin
    /// check. Read the actual stored object, without running conversion at the throw.
    pub(super) fn caught_object_value(&mut self, binding: CatchId, ty: ValueType) -> Result<Value> {
        let packet = self
            .catch_binding_packet(binding)
            .context("catch packet is not in scope")?;
        let payload = self.packet_object(packet);
        let projection = self.allocate(ty);
        self.copy(payload, projection.slot());
        Ok(projection)
    }

    pub(super) fn reason_packet_text(&mut self, value: Value) -> Result<Value> {
        ensure!(
            value.ty == ValueType::builtin(BuiltinKind::ReasonPacket),
            "verified writable packet text"
        );
        Ok(self
            .caught_packet_to_text(ExceptionPacket(value.slot()))?
            .into())
    }

    /// Only the closed primitive-or-started-cell domain can issue this projection.
    /// No other object can supply THROWN_OTHER in that domain.
    pub(super) fn reason_packet_is_promise(&mut self, value: Value) -> Result<Value> {
        ensure!(
            value.ty == ValueType::builtin(BuiltinKind::ReasonPacket),
            "verified writable packet"
        );
        let kind = self.int32_temporary().0;
        self.error_packet_scalar(value.slot(), 3, Element::Scalar(Scalar::Int32), kind);
        let wanted = self.int32_literal(THROWN_OTHER).0;
        Ok(self.tags_equal(kind, wanted).into())
    }

    pub(super) fn reason_packet_is_error(&mut self, value: Value) -> Result<Value> {
        if value.ty == ValueType::UNKNOWN {
            let result = self.temporary(ScalarKind::Boolean);
            let absent = self.literal(ScalarKind::Boolean, "false".into());
            self.copy(absent.slot, result.slot);
            let done = self.label();
            self.branch_if_absent(value, done);
            let error = self.present_box_is_error(value);
            self.copy(error.slot, result.slot);
            self.mark(&done);
            return Ok(result.into());
        }
        ensure!(
            value.ty == ValueType::builtin(BuiltinKind::ReasonPacket),
            "verified writable packet discriminator"
        );
        let result = self.temporary(ScalarKind::Boolean);
        self.error_packet_scalar(
            value.slot(),
            0,
            Element::Scalar(Scalar::Boolean),
            result.slot,
        );
        Ok(result.into())
    }

    pub(super) fn set_caught_scalar(
        &mut self,
        binding: CatchId,
        kind: hir::CaughtScalarKind,
        value: &Expr,
    ) -> Result<Value> {
        let dst = self
            .catch_binding_packet(binding)
            .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
        let value = self.expression(value)?;
        if !(value.ty == kind.value_type()) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AssignmentToACatchBindingDoesNot,
                format_args!(
                    "assignment to a catch binding does not materialize a plain {:?}",
                    kind.scalar()
                ),
            ));
        };
        // Retain the result, which may borrow a slot that a later operand writes.
        // The assignment yields this value even if the catch packet is replaced again.
        let result = self.temporary(kind.scalar());
        self.copy(value.slot(), result.slot);
        self.store_exception_value(result.into(), dst)?;
        Ok(result.into())
    }

    fn store_exception_value(&mut self, value: Value, destination: ExceptionPacket) -> Result<()> {
        let packet = self.pack_exception_value(value)?;
        self.copy(packet.0, destination.0);
        let empty = self.null_object();
        self.copy(empty, packet.0);
        Ok(())
    }

    /// The cell of a packet that holds the reason as an `unknown` value.
    pub(super) const REASON_BOX: usize = 4;

    /// The error flag, payload and thrown kind of an `unknown` value, which its box tells at
    /// run time. A box of an Error has a third cell (`adapt_opaque`).
    fn pack_boxed_reason(
        &mut self,
        packet: ExceptionPacket,
        value: Value,
        ordinary: bool,
    ) -> Result<()> {
        let mut indices = HashMap::default();
        let absent = self.literal(ScalarKind::Boolean, "false".into());
        self.store_frame_slot(&mut indices, packet.0, 0, absent.slot)?;
        let none = self.int32_literal(THROWN_ABSENT).0;
        self.store_frame_slot(&mut indices, packet.0, 3, none)?;
        let end = self.label();
        self.branch_if_absent(value, end);
        let content = self.object_slot();
        let first = self.int32_literal(0).0;
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), first],
            content,
        );
        self.store_frame_slot(&mut indices, packet.0, 1, content)?;
        let error = if ordinary {
            None
        } else {
            let error = self.present_box_is_error(value);
            self.store_frame_slot(&mut indices, packet.0, 0, error.slot)?;
            Some(error)
        };
        let other = self.int32_literal(THROWN_OTHER).0;
        self.store_frame_slot(&mut indices, packet.0, 3, other)?;
        let kind = self.opaque_kind(value);
        for (held, thrown) in [
            (JsKind::String, THROWN_STRING),
            (JsKind::Number, THROWN_NUMBER),
            (JsKind::Boolean, THROWN_BOOLEAN),
        ] {
            let held = self.int32_literal(i32::from(held as u8)).0;
            let same = self.tags_equal(kind, held);
            let next = self.label();
            self.push(same.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let thrown = self.int32_literal(thrown).0;
            self.store_frame_slot(&mut indices, packet.0, 3, thrown)?;
            self.mark(&next);
        }
        if let Some(error) = error {
            let not_error = self.label();
            self.push(error.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(not_error));
            let thrown = self.int32_literal(THROWN_ERROR).0;
            self.store_frame_slot(&mut indices, packet.0, 3, thrown)?;
            self.mark(&not_error);
            self.facts
                .caught_text
                .unprintable
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        self.mark(&end);
        Ok(())
    }

    /// Build a packet without publishing a pending throw. The caller owns the temporary slot
    /// until it publishes or stores the packet and can release that slot.
    fn pack_exception_value(&mut self, value: Value) -> Result<ExceptionPacket> {
        self.require_erased_array_density(value)?;
        // A rejection handler, and a `catch` that asks for the kind, read the reason as `unknown`,
        // a box that carries its kind.
        // Why not only when this program has such a handler: a caller in another program reads
        // the box from the packet this one hands over.
        let reads_reason = self.facts.index.reads_reason_box() || self.facts.callable_from_outside;
        let reason = if reads_reason {
            Some(self.reason_box(value)?)
        } else {
            None
        };
        // Immutable packet cells retain the original payload and absence tag.
        // The discriminator follows actual storage, never a source assertion.
        let packet = ExceptionPacket(self.exception_packet_slot());
        let length = self.int32_literal(if reason.is_some() { 5 } else { 4 });
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length.0], packet.0);
        // An ordinary mixed scalar is the same immutable kind-tagged box as unknown,
        // but no other kind or Error can be stored in it. Its *current* member, not the
        // box object or the original reason, determines the repacked discriminator.
        let ordinary_mixed = matches!(value.ty.payload, Some(PayloadKind::Mixed(kinds)) if !kinds.contains(ScalarKind::BigInt));
        let boxed = value.ty.is_opaque() || ordinary_mixed;
        if boxed {
            self.pack_boxed_reason(packet, value, ordinary_mixed)?;
        }
        let mut error = self.literal(ScalarKind::Boolean, "false".into());
        if value.ty.payload == Some(PayloadKind::Builtin(BuiltinKind::Error)) {
            error = self.is_present(value);
        }
        let tag = self.tag(value);
        let kind = match value.ty.payload {
            _ if boxed => THROWN_ABSENT,
            Some(PayloadKind::Builtin(BuiltinKind::Error)) => THROWN_ERROR,
            Some(PayloadKind::Scalar(ScalarKind::String)) => THROWN_STRING,
            Some(PayloadKind::Scalar(ScalarKind::Number)) => THROWN_NUMBER,
            Some(PayloadKind::Scalar(ScalarKind::Boolean)) => THROWN_BOOLEAN,
            // `pack_boxed_reason` writes what the box holds over this.
            None | Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable) => THROWN_ABSENT,
            Some(_) if self.is_plain_object(value) => THROWN_PLAIN_OBJECT,
            Some(_) => {
                self.facts
                    .caught_text
                    .unprintable
                    .store(true, std::sync::atomic::Ordering::Relaxed);
                THROWN_OTHER
            }
        };
        let kind = self.int32_literal(kind);
        let cells = [(0, error.slot), (2, tag), (3, kind.0)];
        for (index, slot) in cells.into_iter().filter(|&(index, _)| !boxed || index == 2) {
            let index = self.int32_literal(index);
            self.push(packet.0);
            self.push(index.0);
            self.push(slot);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
        }
        if let Some(payload) = value.payload.filter(|_| !boxed) {
            let end = self.label();
            self.branch_if_absent(value, end);
            let index = self.int32_literal(1);
            self.push(packet.0);
            self.push(index.0);
            self.push(payload);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
            self.mark(&end);
        }
        if let Some(reason) = reason
            && let Some(payload) = reason.payload
        {
            let end = self.label();
            self.branch_if_absent(reason, end);
            self.store_frame_slot(&mut HashMap::default(), packet.0, Self::REASON_BOX, payload)?;
            self.mark(&end);
        }
        Ok(packet)
    }
    /// The packet held by this active lexical catch, not the pending throw or a saved
    /// finalizer completion. The slot is established at handler entry and belongs to that
    /// activation. For a read that survives evaluation of another operand, copy the packet
    /// reference rather than keeping only this slot address.
    pub(super) fn catch_binding_packet(&self, binding: CatchId) -> Option<ExceptionPacket> {
        self.control.caught_exceptions.get(&binding).copied()
    }

    /// The caught value as the `unknown` a rejection handler reads: the box the packet holds,
    /// which tells its kind at run time, so no throw site has to be known. Only `typeof` and a
    /// `typeof` narrowing consume it.
    pub(super) fn caught_primitive_value(&mut self, binding: CatchId) -> Result<Value> {
        if self.facts.exceptions.catch_is_written(binding) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TheKindOfAWrittenCatchBinding,
                format_args!(
                    "the kind of a caught value cannot be read where the catch binding is assigned"
                ),
            ));
        }
        let packet = self
            .catch_binding_packet(binding)
            .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
        self.read_reason_box(packet)
    }

    /// Read the immutable packet's actual boxed payload and absence; both a catch read and
    /// a proved writable reason initialize from this same representation.
    pub(super) fn read_reason_box(&mut self, packet: ExceptionPacket) -> Result<Value> {
        let value = self.allocate(ValueType {
            payload: Some(PayloadKind::Unknown),
            null: true,
            undefined: true,
        });
        if let Some(tag) = value.tag {
            self.error_packet_scalar(packet.0, 2, Element::Scalar(Scalar::Int32), tag);
        }
        let done = self.label();
        self.branch_if_absent(value, done);
        let payload = self.error_packet_object(packet.0, Self::REASON_BOX as i32);
        self.copy(payload, value.slot());
        self.mark(&done);
        Ok(value)
    }

    pub(super) fn caught_is_error(&mut self, binding: CatchId) -> Result<Value> {
        let packet = self
            .catch_binding_packet(binding)
            .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
        let result = self.temporary(ScalarKind::Boolean);
        self.error_packet_scalar(packet.0, 0, Element::Scalar(Scalar::Boolean), result.slot);
        Ok(result.into())
    }
}

impl Emitter<'_> {
    /// Retain the lexical value across evaluation that may replace its packet. Participate
    /// in the same completion unwind as a catch slot, without retaining the pending throw.
    pub(super) fn with_caught_packet_snapshot<T>(
        &mut self,
        binding: CatchId,
        consume: impl FnOnce(&mut Self, ExceptionPacket) -> Result<T>,
    ) -> Result<T> {
        let current = self
            .catch_binding_packet(binding)
            .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
        let snapshot = ExceptionPacket(self.exception_packet_slot());
        self.copy(current.0, snapshot.0);
        self.control.packet_scopes.push(snapshot);
        let result = consume(self, snapshot);
        self.control.packet_scopes.pop();
        let result = result?;
        let empty = self.null_object();
        self.copy(empty, snapshot.0);
        Ok(result)
    }

    /// `String(caught)`: the text Node gives, from the kind the packet records. An Error prints as
    /// `name: message` (`Error.prototype.toString`), the other primitives as they print anywhere.
    pub(super) fn caught_to_text(&mut self, binding: CatchId) -> Result<ScalarValue> {
        let packet = self
            .catch_binding_packet(binding)
            .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
        self.caught_packet_to_text(packet)
    }

    pub(super) fn caught_packet_to_text(&mut self, packet: ExceptionPacket) -> Result<ScalarValue> {
        self.facts
            .caught_text
            .used
            .store(true, std::sync::atomic::Ordering::Relaxed);
        self.exception_packet_text(packet, false)
    }

    /// Host diagnostics must not execute user conversion methods or impose the admission
    /// requirements of source-level String(caught) on programs that merely throw.
    pub(super) fn report_uncaught(&mut self, packet: SlotId, entry: &str) -> Result<()> {
        let prefix = format!(
            "[TypeUdon] Uncaught exception in {}.{entry}: ",
            self.program.selection.class_name
        );
        self.report_packet(packet, prefix)
    }

    /// A rejected Promise that no handler takes. It is reported as an uncaught exception is, and
    /// the jobs queued after it still run.
    pub(super) fn report_unhandled_rejection(&mut self, packet: SlotId) -> Result<()> {
        let prefix = format!(
            "[TypeUdon] Unhandled Promise rejection in {}: ",
            self.program.selection.class_name
        );
        self.report_packet(packet, prefix)
    }

    fn report_packet(&mut self, packet: SlotId, prefix: String) -> Result<()> {
        let text = self.exception_packet_text(ExceptionPacket(packet), true)?;
        let prefix = self.literal(ScalarKind::String, prefix);
        let message = self.concat(prefix, text)?;
        self.log_value(message.into(), LogLevel::Error)
    }

    fn exception_packet_text(
        &mut self,
        packet: ExceptionPacket,
        diagnostic: bool,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::String);
        let done = self.label();
        let is_error = self.temporary(ScalarKind::Boolean);
        self.error_packet_scalar(packet.0, 0, Element::Scalar(Scalar::Boolean), is_error.slot);
        let not_error = self.label();
        self.push(is_error.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(not_error));
        let error = self.packet_object(packet);
        let text = self.error_object_text(error, diagnostic)?;
        self.copy(text.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&not_error);
        let tag = self.int32_temporary().0;
        self.error_packet_scalar(packet.0, 2, Element::Scalar(Scalar::Int32), tag);
        let kind = self.int32_temporary().0;
        self.error_packet_scalar(packet.0, 3, Element::Scalar(Scalar::Int32), kind);
        for (discriminator, spelling) in [(1, "null"), (2, "undefined")] {
            let wanted = self.int32_literal(discriminator);
            let matched = self.tags_equal(tag, wanted.0);
            let next = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let text = self.literal(ScalarKind::String, spelling.into());
            self.copy(text.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        let wanted = self.int32_literal(THROWN_PLAIN_OBJECT);
        let matched = self.tags_equal(kind, wanted.0);
        let next = self.label();
        self.push(matched.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(next));
        let text = self.literal(ScalarKind::String, PLAIN_OBJECT_TEXT.into());
        self.copy(text.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&next);
        for (code, scalar, convert) in [
            (THROWN_STRING, ScalarKind::String, Element::String),
            (
                THROWN_NUMBER,
                ScalarKind::Number,
                Element::Scalar(Scalar::Double),
            ),
            (
                THROWN_BOOLEAN,
                ScalarKind::Boolean,
                Element::Scalar(Scalar::Boolean),
            ),
        ] {
            let wanted = self.int32_literal(code);
            let matched = self.tags_equal(kind, wanted.0);
            let next = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let payload = self.temporary(scalar);
            self.error_packet_scalar(packet.0, 1, convert, payload.slot);
            let text = self.exception_scalar_text(payload, diagnostic)?;
            self.copy(text.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        if diagnostic {
            let fallback = self.literal(ScalarKind::String, "<thrown value>".into());
            self.copy(fallback.slot, result.slot);
        }
        self.mark(&done);
        Ok(result)
    }

    fn exception_scalar_text(
        &mut self,
        value: ScalarValue,
        diagnostic: bool,
    ) -> Result<ScalarValue> {
        if diagnostic && value.kind == ScalarKind::Number {
            // A host diagnostic does not promise ECMAScript Number-to-string formatting.
            // Do not link the general JS Number printer merely because a program can throw.
            let text = self.temporary(ScalarKind::String);
            let empty = self.literal(ScalarKind::String, String::new());
            self.abi_extern(
                KnownExtern::StringConcatObjectObject.signature(),
                &[empty.slot, value.slot],
                text.slot,
            );
            return Ok(text);
        }
        // The printer is the general case here: no proof names a thrown number.
        let outer = std::mem::replace(&mut self.mode.printer_site, true);
        let implicit = std::mem::replace(&mut self.mode.implicit_printer, true);
        let text = self.scalar_to_text(value);
        self.mode.printer_site = outer;
        self.mode.implicit_printer = implicit;
        text
    }

    /// The text Node gives the RangeError of a checked allocation, which stores its reason and the
    /// number it carries instead of a message; every other Error keeps its own message.
    fn decode_allocation_message(
        &mut self,
        error: SlotId,
        message: ScalarValue,
        diagnostic: bool,
    ) -> Result<()> {
        let encoding = self.int32_temporary().0;
        self.error_packet_scalar(error, 2, Element::Scalar(Scalar::Int32), encoding);
        let zero = self.int32_literal(0);
        let plain = self.tags_equal(encoding, zero.0);
        let done = self.label();
        let decode = self.label();
        self.push(plain.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(decode));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&decode);
        let reason = self.int32_temporary().0;
        self.error_packet_scalar(error, 4, Element::Scalar(Scalar::Int32), reason);
        let argument = self.temporary(ScalarKind::Number);
        self.error_packet_scalar(error, 3, Element::Scalar(Scalar::Double), argument.slot);
        let fallback = self.literal(ScalarKind::String, "Invalid string length".into());
        self.copy(fallback.slot, message.slot);
        for (code, prefix, fixed) in [
            (3, Some("Invalid count value: "), ""),
            (2, None, "Array buffer allocation failed"),
            (1, Some("Invalid typed array length: "), ""),
            (5, None, "Invalid array length"),
        ] {
            let wanted = self.int32_literal(code);
            let matched = self.tags_equal(reason, wanted.0);
            let next = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let text = match prefix {
                Some(prefix) => {
                    let number = self.exception_scalar_text(argument, diagnostic)?;
                    let head = self.literal(ScalarKind::String, prefix.into());
                    self.concat(head, number)?
                }
                None => self.literal(ScalarKind::String, fixed.into()),
            };
            self.copy(text.slot, message.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        self.mark(&done);
        Ok(())
    }

    /// The text an Error object prints through `Error.prototype.toString`, including the
    /// allocation-error message a checked host constructor stores instead of text.
    pub(super) fn error_object_text(
        &mut self,
        error: SlotId,
        diagnostic: bool,
    ) -> Result<ScalarValue> {
        let name = self.error_member_slot(BuiltinMember::ErrorName, error);
        let stored = self.error_member_slot(BuiltinMember::ErrorMessage, error);
        let message = self.temporary(ScalarKind::String);
        self.copy(stored.slot, message.slot);
        self.decode_allocation_message(error, message, diagnostic)?;
        self.error_text(name, message)
    }

    /// `Error.prototype.toString`: the name alone when the message is empty, the message alone
    /// when the name is, and `name: message` otherwise.
    fn error_text(&mut self, name: ScalarValue, message: ScalarValue) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::String);
        let done = self.label();
        let empty = self.literal(ScalarKind::String, String::new());
        for (own, other) in [(message, name), (name, message)] {
            let blank = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::StringEquality.signature(),
                &[own.slot, empty.slot],
                blank.slot,
            );
            let next = self.label();
            self.push(blank.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            self.copy(other.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        let separator = self.literal(ScalarKind::String, ": ".into());
        let head = self.concat(name, separator)?;
        let full = self.concat(head, message)?;
        self.copy(full.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
}
