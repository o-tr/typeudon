use super::*;
use crate::hir::{ByRefResult, ExternalAccess, ExternalMember, HostEnum};
use typeudon_externs::KnownExtern;

/// A property of an external object that is written through its setter extern.
#[derive(Clone, Copy)]
pub(super) struct ExternalPlace {
    pub(super) member: &'static ExternalMember,
    /// Absent for a static property such as `Time.fixedDeltaTime`.
    pub(super) receiver: Option<Value>,
}

/// The natural result of an authenticated external method, after ABI adaptation.
pub(super) struct ExternalMethodResult {
    pub(super) ty: ValueType,
    program_variable_read: bool,
}

pub(super) fn external_method_result(
    access: &ExternalAccess,
) -> Result<Option<ExternalMethodResult>> {
    let ExternalAccess::Method {
        signature, result, ..
    } = access
    else {
        bail!("external member is not a method");
    };
    let Some(ty) = *result else {
        return Ok(None);
    };
    let program_variable_read = is_program_variable_read(signature);
    numeric_contract::require_external_method_result(program_variable_read, ty)?;
    Ok(Some(ExternalMethodResult {
        ty,
        program_variable_read,
    }))
}

/// A checked property answers its recorded semantic type. An enum getter writes
/// a host enum cell first, but its natural result is the checked JS Number.
pub(super) struct ExternalPropertyRead<'a> {
    getter: &'a str,
    pub(super) ty: ValueType,
    host_enum: Option<&'a HostEnum>,
}

pub(super) fn external_property_read(access: &ExternalAccess) -> Result<ExternalPropertyRead<'_>> {
    let ExternalAccess::Property {
        getter,
        value,
        host_enum,
        ..
    } = access
    else {
        bail!("external member is not a property");
    };
    ensure!(
        host_enum.is_none() || *value == ValueType::plain(ScalarKind::Number),
        "an external enum property requires a checked Number result"
    );
    Ok(ExternalPropertyRead {
        getter,
        ty: *value,
        host_enum: host_enum.as_ref(),
    })
}

impl Emitter<'_> {
    /// The checker has already narrowed a nullable receiver such as a field, whose presence the
    /// backend does not track, so only its payload kind is checked; a null reference faults in the
    /// VM as it does in C#.
    fn external_receiver(member: &ExternalMember, receiver: Value) -> Result<SlotId> {
        let kind = NativeKind::External(member.receiver);
        let present = receiver.ty.present();
        // A derived class holds the same reference, so it calls the base class's member as is.
        if ValueType::native(kind).widens_from(present) {
            return Ok(receiver.slot());
        }
        // A project behaviour is a `UdonBehaviour` handle: a member of the host class runs on it
        // as it would on `this`. It stands in for the host class only as a receiver, never as a
        // value, which `widens_from` keeps apart.
        if let (
            Some(PayloadKind::Native(NativeKind::External(held))),
            Some(PayloadKind::Native(NativeKind::External(owner))),
        ) = (present.payload, Some(PayloadKind::Native(kind)))
            && held.0.behaviour.is_some()
            && held.0.udon == owner.0.udon
        {
            return Ok(receiver.slot());
        }
        Self::native_payload(
            Value {
                ty: present,
                ..receiver
            },
            kind,
        )
    }

    /// A destroyed UnityEngine.Object still holds a reference, so Unity's equality is the null
    /// test those types define; other references are absent only when the reference is null.
    /// Stored values re-run it on every read because an object can be destroyed after the store.
    pub(super) fn set_external_presence(&mut self, result: Value) {
        self.set_presence_from_payload(result, false);
    }

    /// Re-tests a `UnityEngine.Object` just read from a record field or an array element,
    /// whose stored tag predates any destruction. Why only where the tag says present: the
    /// payload cell of an absent read is not written, and may hold an earlier object.
    pub(super) fn judge_destroyed(&mut self, result: Value) {
        let (Some(payload), Some(tag)) = (result.payload, result.tag) else {
            return;
        };
        let test = nullable::absence(result.ty.payload);
        // Only Unity's equality can turn absent after the store.
        if test != nullable::Absence::Destroyable {
            return;
        }
        let end = self.label();
        let present = self.tag_literal(0);
        let tagged_present = self.tags_equal(tag, present);
        self.push(tagged_present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let Some(destroyed) = self.absent_reference(payload, test) else {
            return;
        };
        self.push(destroyed.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let null_tag = self.tag_literal(1);
        self.copy(null_tag, tag);
        self.mark(&end);
    }

    /// The presence of what an extern has just answered. A string the host answers null is a null reference, not an
    /// empty string, but only an extern's own result can be judged by its payload: a stored string that was set
    /// absent keeps its old payload, so snapshots must keep the tag they have.
    pub(super) fn set_extern_result_presence(&mut self, result: Value) {
        self.set_presence_from_payload(result, true);
    }

    fn set_presence_from_payload(&mut self, result: Value, answered: bool) {
        let (Some(payload), Some(tag)) = (result.payload, result.tag) else {
            return;
        };
        let test = nullable::absence(result.ty.payload);
        match test {
            nullable::Absence::Destroyable | nullable::Absence::Reference => {}
            nullable::Absence::AnsweredReference if answered => {}
            nullable::Absence::AnsweredReference | nullable::Absence::Tag => return,
        }
        let end = self.label();
        // An `undefined` tag of a stored value owns no reference to judge, so the payload test must
        // not turn it into `null`. Why not for an extern's answer: its tag cell may still hold the
        // `undefined` of an earlier pass, and the fresh payload has to be judged.
        if result.ty.undefined && !answered {
            let undefined = self.tag_literal(2);
            let is_undefined = self.tags_equal(tag, undefined);
            let judge = self.label();
            self.push(is_undefined.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(judge));
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&judge);
        }
        let Some(absent) = self.absent_reference(payload, test) else {
            return;
        };
        let present = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let null_tag = self.tag_literal(1);
        self.copy(null_tag, tag);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        let present_tag = self.tag_literal(0);
        self.copy(present_tag, tag);
        self.mark(&end);
    }

    /// The payload an extern receives for a declared parameter. An absent nullable value may
    /// leave a stale reference in its payload, so the tag decides whether to pass null.
    fn external_argument(&mut self, value: Value, expected: ValueType) -> Result<SlotId> {
        // As for a receiver, a nonnullable parameter receives what the checker narrowed.
        let value = if expected.nullable()
            || (expected.payload != value.ty.payload && !expected.widens_from(value.ty))
        {
            value
        } else {
            Value {
                ty: value.ty.present(),
                ..value
            }
        };
        super::nullable::reject_number_for_single(expected, value.ty)?;
        ensure!(
            expected.accepts(value.ty),
            "external argument requires its actual declared payload kind"
        );
        // A parameter the host accepts as null takes a null cell of its own type for the null tag.
        let native = match expected.payload {
            Some(PayloadKind::Native(kind)) if expected.null => Some(kind),
            Some(PayloadKind::Scalar(ScalarKind::String)) if expected.null => None,
            _ => return Ok(value.slot()),
        };
        Ok(self.null_tested_argument(value, |this| match native {
            Some(kind) => this.native_slot(kind),
            None => this.heap_cell("null_string", "SystemString"),
        }))
    }

    /// An enum parameter needs a cell of its selected type. A getter scratch cell
    /// cannot survive reentry, suspension or a branch into a different evaluation.
    pub(super) fn enum_argument(&mut self, value: Value, host_enum: &HostEnum) -> Result<SlotId> {
        use typeudon_hir::literals::{NegativeZero, int32_value};
        let scalar = value
            .plain()
            .ok()
            .filter(|scalar| scalar.kind == ScalarKind::Number);
        if let Some(&slot_views::EnumView {
            cell,
            start,
            private,
        }) = scalar.and_then(|s| self.proof.enum_views.get(&s.slot))
            && self.buffer.heap[cell.0].ty.name() == host_enum.udon
            && self.buffer.code.get(start..).is_some_and(|ops| {
                ops.iter().all(|op| match op {
                    Instruction::Push(_) | Instruction::Copy => true,
                    Instruction::Extern(signature, _) => {
                        let effect = typeudon_externs::effect(signature);
                        // Admission can expand a reenterable callee into a one-shot
                        // caller. The callee may still own a separate frame at emission.
                        private
                            && effect.reads == typeudon_externs::Reads::All
                            && (effect.cannot_run_project_code()
                                || self
                                    .call
                                    .calls
                                    .last()
                                    .is_some_and(|id| !self.facts.call_graph.reenterable(*id)))
                    }
                    Instruction::Label(_)
                    | Instruction::Jump(_)
                    | Instruction::JumpIfFalse(_)
                    | Instruction::JumpIndirect(_)
                    | Instruction::Return
                    | Instruction::SaveFrame(_)
                    | Instruction::RestoreFrame(_) => false,
                })
            })
        {
            return Ok(cell);
        }
        let Some(member) = scalar
            .and_then(|s| self.proof.known_numbers.get(&s.slot))
            .and_then(|bits| int32_value(f64::from_bits(*bits), NegativeZero::Refused))
            .filter(|number| {
                host_enum.values.contains(number)
                    || typeudon_externs::signed_enum_domain(host_enum.udon)
            })
        else {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AHostEnumArgumentMustBeA,
                format_args!("a host enum argument must be a constant member of its enum"),
            ));
        };
        Ok(self.enum_literal(host_enum.udon, member))
    }

    pub(super) fn external_call(
        &mut self,
        member: &'static ExternalMember,
        receiver: Option<Value>,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        let ExternalAccess::Method {
            signature,
            arguments: expected,
            type_argument,
            component_result,
            result_by_reference,
            enums,
            ..
        } = &member.access
        else {
            bail!("external member is not a method");
        };
        ensure!(
            arguments.len() == expected.len(),
            "external call argument count mismatch"
        );
        let mut inputs = match receiver {
            Some(receiver) => vec![Self::external_receiver(member, receiver)?],
            None => {
                ensure!(member.is_static, "external instance call lacks receiver");
                Vec::new()
            }
        };
        for ((argument, expected), host_enum) in arguments.iter().zip(expected).zip(enums) {
            inputs.push(match host_enum {
                Some(host_enum) => self.enum_argument(*argument, host_enum)?,
                None => self.external_argument(*argument, *expected)?,
            });
        }
        if let Some((position, clr, _)) = type_argument {
            let class = self.heap_cell("type", "SystemType");
            self.buffer.heap[class.0].initializer = Some((*clr).to_owned());
            // The receiver, when there is one, precedes every declared parameter.
            inputs.insert(position + usize::from(receiver.is_some()), class);
        }
        let Some(ExternalMethodResult {
            ty,
            program_variable_read,
        }) = external_method_result(&member.access)?
        else {
            self.around_reentry(member.runs_no_program_code, |e| {
                e.abi_void(signature, &inputs);
                []
            });
            return Ok(None);
        };
        let result = self.allocate(ty);
        if let Some(policy) = result_by_reference {
            let flag = self.heap_cell("ok", "SystemBoolean");
            let output = result.slot();
            self.around_reentry(member.runs_no_program_code, |e| {
                e.abi_by_reference(signature, &inputs, output, flag);
                [output, flag]
            });
            if *policy == ByRefResult::UndefinedOnFailure {
                let tag = result
                    .tag
                    .context("a checked optional extern result needs a presence tag")?;
                // The host writes both outputs on every call. Only Bool determines presence,
                // even if the false response wrote what would otherwise be a valid value.
                let absent = self.tag_literal(2);
                self.copy(absent, tag);
                let done = self.label();
                self.push(flag);
                self.buffer.code.push(Instruction::JumpIfFalse(done));
                let present = self.tag_literal(0);
                self.copy(present, tag);
                self.mark(&done);
            }
        } else if *component_result {
            let component = self.heap_cell("component", "UnityEngineComponent");
            self.around_reentry(member.runs_no_program_code, |e| {
                e.abi_extern(signature, &inputs, component);
                [component]
            });
            self.copy(component, result.slot());
        } else if let Some(convert) = program_variable_conversion(program_variable_read, ty) {
            // Why the answer is converted into a fresh slot: a read into a typed slot retypes
            // that slot as an object, and copies of it stay objects, which a typed extern such as
            // an array element store refuses as its value.
            let cell = self.heap_cell("variable", "SystemObject");
            self.around_reentry(member.runs_no_program_code, |e| {
                e.abi_extern(signature, &inputs, cell);
                [cell]
            });
            if ty.payload == Some(PayloadKind::Scalar(ScalarKind::String))
                && (ty.null || ty.undefined)
            {
                // Why a test of the cell: the conversion of a null answers the empty string.
                let null = self.null_object();
                let absent = self.temporary(ScalarKind::Boolean);
                self.abi_extern(
                    KnownExtern::ReferenceEquals.signature(),
                    &[cell, null],
                    absent.slot,
                );
                let present = self.label();
                let end = self.label();
                self.push(absent.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(present));
                self.copy(null, result.slot());
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&present);
                self.abi_extern(convert, &[cell], result.slot());
                self.mark(&end);
            } else {
                self.abi_extern(convert, &[cell], result.slot());
            }
        } else {
            let output = result.slot();
            self.around_reentry(member.runs_no_program_code, |e| {
                e.abi_extern(signature, &inputs, output);
                [output]
            });
        }
        self.slots.fresh_results.insert(result.slot());
        self.set_extern_result_presence(result);
        Ok(Some(result))
    }

    pub(super) fn external_construct(
        &mut self,
        member: &'static ExternalMember,
        arguments: &[Value],
    ) -> Result<Value> {
        let ExternalAccess::Constructor {
            signature,
            arguments: expected,
        } = &member.access
        else {
            bail!("external member is not a constructor");
        };
        ensure!(
            arguments.len() == expected.len(),
            "external constructor argument count mismatch"
        );
        let result = self.allocate(ValueType::native(NativeKind::External(member.receiver)));
        let output = result.slot();
        if member.receiver.0.constant_components == Some(arguments.len())
            && let Some(initializer) = self.constant_vector(arguments, arguments.len())
        {
            // A struct of constants is a heap constant, as UdonSharp emits; no extern runs and
            // the read-only surface never writes it.
            self.buffer.heap[output.0].initializer = Some(initializer);
            return Ok(result);
        }
        let mut inputs = Vec::with_capacity(arguments.len());
        for (argument, expected) in arguments.iter().zip(expected) {
            inputs.push(self.external_argument(*argument, *expected)?);
        }
        self.around_reentry(member.runs_no_program_code, |e| {
            e.abi_extern(signature, &inputs, output);
            [output]
        });
        self.slots.fresh_results.insert(output);
        Ok(result)
    }

    pub(super) fn behaviour_owner_value(&mut self, ty: ValueType) -> Value {
        let value = self.allocate(ty);
        // Udon binds the owning component before this program runs.
        self.buffer.owner_slots.insert(value.slot());
        value
    }

    pub(super) fn external_read(
        &mut self,
        member: &'static ExternalMember,
        receiver: Option<Value>,
    ) -> Result<Value> {
        match &member.access {
            ExternalAccess::Owner => {
                let ty = NativeMember::External(member)
                    .read_type()
                    .context("the owner component is read")?;
                Ok(self.behaviour_owner_value(ty))
            }
            ExternalAccess::Property { .. } => {
                let property = external_property_read(&member.access)?;
                let inputs: Vec<SlotId> = match receiver {
                    Some(receiver) => vec![Self::external_receiver(member, receiver)?],
                    None => Vec::new(),
                };
                if let Some(host_enum) = property.host_enum {
                    let [integer] = self.around_reentry(member.runs_no_program_code, |e| {
                        let (integer, _) =
                            e.enum_getter(host_enum.udon, property.getter, &inputs, None);
                        [integer.0]
                    });
                    return Ok(self.int32_number(integer::Int32Value(integer)).into());
                }
                let result = self.allocate(property.ty);
                let output = result.slot();
                self.around_reentry(member.runs_no_program_code, |e| {
                    e.abi_extern(property.getter, &inputs, output);
                    [output]
                });
                self.slots.fresh_results.insert(result.slot());
                self.set_extern_result_presence(result);
                Ok(result)
            }
            ExternalAccess::Method { .. } | ExternalAccess::Constructor { .. } => {
                bail!("external method is not a value")
            }
        }
    }

    pub(super) fn read_external_place(&mut self, place: ExternalPlace) -> Result<Value> {
        self.external_read(place.member, place.receiver)
    }

    pub(super) fn store_external_place(
        &mut self,
        place: ExternalPlace,
        value: Value,
    ) -> Result<()> {
        let ExternalAccess::Property {
            setter: Some(setter),
            value: expected,
            host_enum,
            ..
        } = &place.member.access
        else {
            bail!("external place is built only for a property with a setter");
        };
        let mut inputs = Vec::new();
        if let Some(receiver) = place.receiver {
            inputs.push(Self::external_receiver(place.member, receiver)?);
        }
        inputs.push(match host_enum {
            Some(host_enum) => self.enum_argument(value, host_enum)?,
            None => self.external_argument(value, *expected)?,
        });
        // Why every setter: no catalog row answers for a property write (`place_leaves_call_graph`).
        self.around_reentry(false, |e| {
            e.abi_void(setter, &inputs);
            []
        });
        Ok(())
    }
}

/// The conversion that turns what `GetProgramVariable` answers into a value of `ty`, for the
/// scalar kinds that have one; `None` for any other answer, which is read as it is.
fn program_variable_conversion(program_variable_read: bool, ty: ValueType) -> Option<&'static str> {
    if !program_variable_read {
        return None;
    }
    let PayloadKind::Scalar(kind) = ty.payload? else {
        return None;
    };
    if (ty.null || ty.undefined) && kind != ScalarKind::String {
        return None;
    }
    Some(match kind {
        ScalarKind::Number => KnownExtern::ConvertToDoubleObject.signature(),
        ScalarKind::Boolean => KnownExtern::ConvertToBoolean.signature(),
        ScalarKind::UdonInt => KnownExtern::ConvertToInt32Object.signature(),
        ScalarKind::Single => KnownExtern::ConvertToSingleObject.signature(),
        ScalarKind::UdonByte => KnownExtern::ConvertToByteObject.signature(),
        ScalarKind::UdonUInt => KnownExtern::ConvertToUInt32Object.signature(),
        ScalarKind::UdonLong => KnownExtern::ConvertToInt64Object.signature(),
        // A bigint is held as its decimal text.
        ScalarKind::BigInt | ScalarKind::String => KnownExtern::ConvertToString.signature(),
        // Why none: no conversion of an object to UInt64 is an extern the host answers for.
        ScalarKind::UdonULong => return None,
    })
}

fn is_program_variable_read(signature: &str) -> bool {
    typeudon_externs::entry(signature).is_some_and(|row| row.id.is_program_variable_read())
}
