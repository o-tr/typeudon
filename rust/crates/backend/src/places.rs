use super::*;
use analysis::absent_properties::Holder;
use typeudon_externs::KnownExtern;

impl LValue {
    /// The actual selected place must be readable and remain the same place across the RHS. An
    /// append receipt is not a read: preserve its earlier validation failure before the RHS check.
    pub(super) fn require_logical_assignment(self, rhs_active: bool) -> Result<()> {
        use crate::refusals::RuleId;
        if !matches!(
            self,
            Self::Slot(_) | Self::ErrorField { .. } | Self::ArrayElement(_) | Self::ObjectField(_)
        ) {
            return Err(RuleId::LogicalAssignmentRequiresSupportedPlace.error());
        }
        if matches!(self, Self::ArrayElement(place) if place.may_append()) {
            return Err(RuleId::LogicalAssignmentToAnElementThatMay.error());
        }
        if matches!(self, Self::ArrayElement(_)) && rhs_active {
            return Err(RuleId::LogicalAssignmentRequiresStableIndexedPlace.error());
        }
        Ok(())
    }
}

impl Emitter<'_> {
    pub(super) fn field_value(
        &mut self,
        target: FieldTarget,
        receiver: Option<&Expr>,
    ) -> Result<Value> {
        if let (
            FieldTarget::Builtin(member),
            Some(Expr {
                kind: ExprKind::Caught(binding),
                ..
            }),
        ) = (target, receiver)
        {
            let packet = self
                .catch_binding_packet(*binding)
                .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
            let error = self.packet_object(packet);
            return Ok(self.error_member_slot(member, error).into());
        }
        let receiver = match (target, receiver) {
            (FieldTarget::ArrayLength, Some(receiver)) => Some(self.array_operand(receiver)?),
            (_, receiver) => receiver.map(|expr| self.expression(expr)).transpose()?,
        };
        match target {
            FieldTarget::Builtin(member) => {
                self.builtin_member(member, receiver.expect("builtin receiver"))
            }
            FieldTarget::MapSize(kind) => self.map_size(kind, receiver.expect("Map receiver")),
            FieldTarget::Behavior(field) => {
                if field == hir::ASYNC_PEER_CONTEXT {
                    self.ensure_async_peer_driver()?;
                }
                if let Some(receiver) = self.storage.persistent_objects.get(&field).copied() {
                    return self.object_value(receiver);
                }
                let place = *self
                    .storage
                    .fields
                    .get(&field)
                    .ok_or_else(|| anyhow::anyhow!("behavior field missing"))?;
                self.snapshot(place)
            }
            FieldTarget::Object { shape, field } => {
                self.projected_object_value(receiver, shape, field)
            }
            FieldTarget::ObjectPresence { shape, field, .. } => {
                let place = self.projected_object_place(receiver, shape, field, false)?;
                Ok(self.object_property_presence(place).into())
            }
            FieldTarget::Native(NativeMember::BehaviourOwner(owner)) => {
                anyhow::ensure!(receiver.is_none(), "nominal owner has no receiver");
                Ok(self.behaviour_owner_value(ValueType::native(NativeKind::External(owner))))
            }
            FieldTarget::Native(member @ NativeMember::VectorConstant(kind, constant)) => {
                let ty = member.read_type().context("a constant is read")?;
                let value = self.allocate(ty);
                self.abi_extern(
                    &typeudon_externs::signature(
                        kind.udon_type(),
                        &format!("get_{}", constant.name()),
                        &[],
                        kind.udon_type(),
                    ),
                    &[],
                    value.slot(),
                );
                Ok(value)
            }
            FieldTarget::Native(member @ NativeMember::MathfConstant(constant)) => match constant
                .value()
            {
                Some(value) => Ok(self.single_literal(value).into()),
                None => {
                    let ty = member.read_type().context("a constant is read")?;
                    let value = self.allocate(ty);
                    self.abi_extern(KnownExtern::MathfGetEpsilon.signature(), &[], value.slot());
                    Ok(value)
                }
            },
            FieldTarget::Native(NativeMember::External(member)) => {
                self.external_read(member, receiver)
            }
            FieldTarget::Native(op) => self.native_member(op, receiver.expect("native receiver")),
            FieldTarget::ArrayLength => self
                .array_length_member(receiver.expect("array receiver"))
                .map(Into::into),
            FieldTarget::StringLength => self
                .string_length(receiver.expect("string receiver"))
                .map(Into::into),
        }
    }
    /// `disturbed` says that code runs between capturing the place and using it, so an object
    /// receiver is copied first.
    pub(super) fn assignment_lvalue(
        &mut self,
        target: &hir::Place,
        disturbed: bool,
    ) -> Result<LValue> {
        match target {
            hir::Place::Module(id) => {
                let place = self.initialized_module_place(*id)?;
                Ok(LValue::Slot(place))
            }
            hir::Place::Local(id) => {
                let place = self.lookup(*id)?;
                Ok(LValue::Slot(place))
            }
            hir::Place::Index { array, index } => {
                self.array_element(array, index).map(LValue::ArrayElement)
            }
            hir::Place::Field {
                target: FieldTarget::Behavior(field),
                receiver,
            } => {
                // The checked current-owner route still evaluates the authored
                // receiver before the RHS, even when accessing program storage.
                if let Some(receiver) = receiver {
                    self.expression(receiver)?;
                }
                let place = *self
                    .storage
                    .fields
                    .get(field)
                    .ok_or_else(|| anyhow::anyhow!("behavior field missing"))?;
                Ok(LValue::Slot(place))
            }
            hir::Place::Field {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                let receiver_expr = receiver.as_deref();
                let receiver = receiver_expr
                    .map(|expr| self.expression(expr))
                    .transpose()?;
                let mut place = self.projected_object_place(receiver, *shape, *field, disturbed)?;
                place.holder = match receiver_expr {
                    Some(receiver) => Holder::Expr(receiver.id),
                    None => self
                        .call
                        .calls
                        .last()
                        .map_or(Holder::Anywhere, |id| Holder::This(*id)),
                };
                // Why this guard remains beside admission's: a place of the initializing
                // class answers mutable only until its receiver is published, which this
                // visit knows and the place facts do not. Admission refuses every statically
                // read-only place, so this guard now decides only that publication state; it
                // stays here rather than in a second pre-emission readiness walk.
                // Why the constructor copy is exempt: it assigns the base's readonly fields on
                // an instance whose layout is ready, which is the one place a readonly field
                // is written.
                let in_copy = matches!(
                    receiver_expr.map(|expr| &expr.kind),
                    None | Some(ExprKind::This)
                ) && self
                    .call
                    .calls
                    .last()
                    .is_some_and(|id| self.objects.constructor_methods.contains(id));
                PlaceStorageKind::ObjectField.require_writable_object(place.mutable || in_copy)?;
                Ok(LValue::ObjectField(place))
            }
            hir::Place::Field {
                target: FieldTarget::ObjectPresence { shape, field, .. },
                receiver,
            } => {
                let receiver = receiver
                    .as_deref()
                    .map(|expr| self.expression(expr))
                    .transpose()?;
                let place = self.projected_object_place(receiver, *shape, *field, disturbed)?;
                PlaceStorageKind::ObjectPresence.require_writable_object(place.mutable)?;
                Ok(LValue::ObjectPresence(place))
            }
            hir::Place::Field {
                target: FieldTarget::Native(NativeMember::External(member)),
                receiver,
            } => {
                let receiver = receiver
                    .as_deref()
                    .map(|expr| self.expression(expr))
                    .transpose()?;
                Ok(LValue::External(external::ExternalPlace {
                    member,
                    receiver,
                }))
            }
            hir::Place::Field {
                target: FieldTarget::Builtin(member @ BuiltinMember::ErrorField(..)),
                receiver: Some(receiver),
            } => {
                let packet = if let ExprKind::Caught(binding) = receiver.kind {
                    let packet = self
                        .catch_binding_packet(binding)
                        .ok_or_else(|| anyhow::anyhow!("catch packet is not in scope"))?;
                    self.packet_object(packet)
                } else {
                    let receiver = self.expression(receiver)?;
                    receivers::ErrorReceiver::require(receiver.ty)?;
                    receiver.slot()
                };
                Ok(LValue::ErrorField {
                    packet,
                    member: *member,
                })
            }
            _ => unreachable!("admission refuses the other members of a place"),
        }
    }
    /// The audit half of the place parity check: the mutability and payload type this
    /// emission projected for one assignment target, recorded beside the place facts
    /// established before emission. Only the final outlined emission is recorded, as for
    /// the expression-type audit; the other visits decide by rules of their own.
    #[cfg(feature = "type-audit")]
    pub(super) fn audit_place(&mut self, id: ExprId, target: &LValue) {
        if self.mode.validating || !self.mode.outlined {
            return;
        }
        let place = match target {
            LValue::ObjectField(place) | LValue::ObjectPresence(place) => place,
            _ => return,
        };
        let Some(audit) = &self.audit else {
            return;
        };
        let mut guard = audit
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        guard
            .observed_places
            .entry(id)
            .or_default()
            .push(ObservedPlace {
                mutable: place.mutable,
                ty: place.ty,
            });
    }
    /// Without the audit feature there is nothing to record.
    #[cfg(not(feature = "type-audit"))]
    pub(super) fn audit_place(&mut self, _id: ExprId, _target: &LValue) {}

    pub(super) fn read_lvalue(&mut self, target: LValue) -> Result<Value> {
        match target {
            LValue::Slot(p) => self.snapshot(p),
            LValue::ObjectField(p) => Ok(self.load_object_field(p)),
            LValue::ObjectPresence(p) => Ok(self.object_property_presence(p).into()),
            LValue::ArrayElement(p) => self.read_array_place(p),
            LValue::External(p) => self.read_external_place(p),
            LValue::ErrorField { packet, member } => {
                Ok(self.error_member_slot(member, packet).into())
            }
        }
    }
    pub(super) fn store_lvalue(&mut self, target: LValue, value: Value) -> Result<()> {
        match target {
            LValue::Slot(p) => match self.int32_field_cell(&p) {
                Some(cell) => self.store_int32_field(cell, value),
                None => self.copy_value(value, p.value),
            },
            LValue::ObjectField(p) => self.store_object_field(p, value),
            LValue::ObjectPresence(p) => self.store_object_property_presence(p, value),
            LValue::ArrayElement(p) => self.store_array_place(p, value),
            LValue::External(p) => self.store_external_place(p, value),
            LValue::ErrorField { packet, member } => self.store_error_field(packet, member, value),
        }
    }
}
