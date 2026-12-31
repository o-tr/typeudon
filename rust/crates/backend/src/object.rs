use super::*;
use crate::construction::{ConstructionRefusal, object_layout_size};
use analysis::absent_properties::{Holder, Slot};
use analysis::constructor_flow::ConstructorFlow;
use analysis::numeric_storage::Carrier;
use typeudon_externs::KnownExtern;

// Project records and class instances share one identity-bearing descriptor.
// Cell zero holds the number of the concrete header (`HeaderNumbers`); each field has payload and absence tag.
pub(super) const SHAPE_HEADER_OFFSET: i32 = 0;
/// The number each header has in the emitted program. The single place that assigns it.
/// Why in the order the emission first asks and not the identity of the layout: an identity can be
/// a position in the linked text, or count records nothing here creates, so a declaration this
/// program does not run would change its output. Why each program may count on its own: only the
/// program that wrote a header reads it. A record whose header can be read crosses to another
/// program as a copy (`record_arguments::Layout`), and an owner reference is resolved by the
/// program whose lifetime cookie it carries. A clone of the emitter may number on its own as well:
/// its code is never kept.
#[derive(Clone, Default)]
pub(super) struct HeaderNumbers(HashMap<HeaderId, u32>);

impl HeaderNumbers {
    /// Counts from one: zero is what a cell holds before a header is read into it.
    pub(super) fn number(&mut self, header: HeaderId) -> u32 {
        let next = self.0.len() as u32 + 1;
        *self.0.entry(header).or_insert(next)
    }
}

/// Refuses the read of a member of `value` where nothing proves that `value` is present.
pub(super) fn require_present(value: Value) -> Result<()> {
    if value.ty.nullable() {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::PresenceDemand,
            format_args!(
                "nullable object receiver requires a presence guard: copy the value into a local (`const v = a[i];`), test the local and use it"
            ),
        ));
    }
    Ok(())
}
fn field_payload_offset(ordinal: usize) -> i32 {
    // All layouts are checked by object_layout_size before allocation.
    (1 + ordinal * 2) as i32
}
fn field_tag_offset(ordinal: usize) -> i32 {
    field_payload_offset(ordinal) + 1
}

/// The fields a constructor assigns before anything can observe them, so that the undefined marker
/// written when the object is allocated is overwritten without ever being read.
///
/// Only the leading statements of the form `this.field = value` count, and the first statement of
/// any other form ends the list: it could read a field that is still unwritten, call a method or
/// leave early. A value counts when it cannot reach the receiver and is always present, so the
/// assignment stores both the payload and the tag; a value that may be absent skips the payload
/// store, which would leave the allocation's placeholder out. A constructor that never returns
/// normally has no object to observe, so an expression that throws changes nothing.
fn assigned_before_observed(
    functions: &HashMap<FunctionId, Function>,
    presence: &refine::Analysis,
    constructor: &Function,
) -> HashSet<FieldId> {
    let leaves_alone =
        |value: &Expr| analysis::constructor_effects::leaves_object_alone(functions, value);
    // Every default runs after the fields are allocated and before the body, in any order, so one
    // that can reach the receiver could read a marker this skips, whichever parameter it belongs to.
    let default_reaches_receiver = constructor.parameters.iter().any(|parameter| {
        matches!(&parameter.initialization, ParameterInit::Default(default) if !leaves_alone(default))
    });
    let mut assigned = HashSet::default();
    if default_reaches_receiver {
        return assigned;
    }
    for statement in &constructor.body.statements {
        let StmtKind::Eval(Expr {
            kind:
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target:
                        Place::Field {
                            target: FieldTarget::Object { field, .. },
                            receiver,
                        },
                    value,
                },
            ..
        }) = &statement.kind
        else {
            break;
        };
        // No receiver names the object under construction; another one is some other object.
        let on_this = receiver
            .as_ref()
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
        if !on_this || !leaves_alone(value) || !presence.present_value(value.id) {
            break;
        }
        assigned.insert(*field);
    }
    assigned
}

/// The fields that some store leaves unset (`Literal::Unset`).
pub(super) fn unset_fields(program: &Program) -> HashSet<FieldId> {
    struct Stores(HashSet<FieldId>);
    impl hir::visit::Visit for Stores {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Assign {
                target:
                    Place::Field {
                        target: FieldTarget::Object { field, .. },
                        ..
                    },
                value,
                ..
            } = &expr.kind
                && matches!(value.kind, ExprKind::Literal(Literal::Unset(_)))
            {
                self.0.insert(*field);
            }
            hir::visit::walk_expr(self, expr);
        }
    }
    let mut stores = Stores(HashSet::default());
    hir::visit::program(&mut stores, program);
    stores.0
}

#[derive(Clone)]
pub(super) struct Readiness {
    pub(super) constructor: FunctionId,
    pub(super) initialized: HashSet<usize>,
    pub(super) required: Vec<ValueType>,
    pub(super) live: bool,
    pub(super) published: bool,
    pub(super) body_started: bool,
    /// The expression of a field initializer is running, before the constructor body starts.
    pub(super) in_field_initializer: bool,
    /// The states of the body, from where it starts: what the three flags above hold at each of
    /// its statements and expressions.
    pub(super) flow: Option<std::sync::Arc<ConstructorFlow>>,
}
impl Readiness {
    pub(super) fn complete(&self) -> Result<()> {
        if self.live && self.initialized.len() != self.required.len() {
            return Err(
                ConstructionRefusal::ConstructorNormalExitDoesNotEstablishEveryReadyField.error(),
            );
        }
        Ok(())
    }
    pub(super) fn complete_fields(&self) -> bool {
        self.initialized.len() == self.required.len()
    }
}

#[derive(Clone, Copy)]
enum ObjectLayout {
    Initializing(FunctionId),
    Ready(ShapeId),
}

/// The cells of a class whose one live instance does not need a cell array (see
/// `analysis::receiver_objects`): `cells[i]` holds field ordinal `i`, payload and tag. Every handle of the
/// class is `handle`, which is never written: nothing reads an instance of the class as a value.
#[derive(Clone)]
pub(super) struct FixedObject {
    pub(super) handle: SlotId,
    pub(super) cells: Vec<Value>,
    /// For a `Uint8Array` field, a cell that every store of a present array to the field also
    /// writes with its length as a Number, so an index into the field's array reads the length from
    /// it instead of calling `get_Length` and converting.
    ///
    /// Why only fixed objects: their cells are the one place a field lives, so every store passes
    /// through `store_object_field`; a field in a cell array could be written through another
    /// handle of the same array without a companion to update.
    pub(super) lengths: Vec<Option<SlotId>>,
    /// The same length as an Int32, beside `lengths`: an index that is already an Int32 is tested
    /// against it without converting either side to a Double. Why not only this cell: an index
    /// that is a Double would pay a conversion of the length it did not pay before.
    pub(super) int32_lengths: Vec<Option<SlotId>>,
}

#[derive(Clone, Copy)]
pub(super) struct ObjectHandle {
    layout: ObjectLayout,
    pub(super) slot: SlotId,
}

#[derive(Clone, Copy)]
pub(super) struct ObjectPlace {
    receiver: ObjectHandle,
    ordinal: usize,
    pub(super) ty: ValueType,
    pub(super) mutable: bool,
    /// The field's tag cell already holds a tag, so a store whose type has no tag cell of its own
    /// to distinguish (not nullable) would only rewrite the present tag.
    tag_stored: bool,
    /// The expression that names the object, for `PresentUndefined`.
    pub(super) holder: Holder,
}

impl Emitter<'_> {
    pub(super) fn view_upcast(&self, value: Value, view: ViewId) -> Result<Value> {
        let ty = store_fit::view_upcast_type(&self.program.objects, value.ty, view)
            .map_err(store_fit::adaptation_error)?;
        Ok(Value { ty, ..value })
    }
    /// A union-view value read as one member's view. The caller requires the owned control-flow
    /// certificate that every shape the value may hold is one of the member's.
    pub(super) fn view_narrow(&self, value: Value, view: ViewId) -> Result<Value> {
        let Some(PayloadKind::View(_)) = value.ty.payload else {
            bail!("view narrowing requires an interface handle")
        };
        require_present(value)?;
        ensure!(
            self.objects.views.contains_key(&view),
            "unknown interface view"
        );
        Ok(Value {
            ty: ValueType {
                payload: Some(PayloadKind::View(view)),
                ..value.ty
            },
            ..value
        })
    }
    pub(super) fn view_downcast(&self, value: Value, shape: ShapeId) -> Result<Value> {
        if value.ty.payload == Some(PayloadKind::Object(shape)) {
            require_present(value)?;
            return Ok(value);
        }
        let Some(PayloadKind::View(view)) = value.ty.payload else {
            bail!("view projection requires an interface handle")
        };
        require_present(value)?;
        ensure!(
            self.objects.views[&view]
                .implementations
                .contains_key(&self.objects.copied_class(shape)),
            "shape is outside the interface view"
        );
        // The caller requires an owned control-flow certificate for this projection.
        Ok(Value {
            ty: ValueType::object(shape),
            ..value
        })
    }
    pub(super) fn view_is(&mut self, value: Value, headers: &[HeaderId]) -> Result<Value> {
        // The operand was evaluated by expression lowering. Empty membership never needs a
        // header read, even for an absent value or a view that represents several classes.
        if headers.is_empty() {
            return Ok(self.literal(ScalarKind::Boolean, "false".into()).into());
        }
        // Why the test of absence is part of this one: an operand that is not a variable is read
        // once, so the caller cannot read it again to test it for absence first.
        if value.ty.nullable() {
            let result = self.is_present(value);
            let end = self.label();
            self.push(result.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let test = self.view_is(value.present(), headers)?;
            self.copy(test.slot(), result.slot);
            self.mark(&end);
            return Ok(result.into());
        }
        match value.ty.payload {
            Some(PayloadKind::Object(actual))
                if let Some(header) = self.objects.layout_header_domain(actual).singleton() =>
            {
                return Ok(self
                    .literal(ScalarKind::Boolean, headers.contains(&header).to_string())
                    .into());
            }
            // Why not read the header: a view of one class holds only that class, and the handle
            // of a fixed object keeps its header only when a view of several classes reads it
            // (`dispatches_by_header`).
            Some(PayloadKind::View(view))
                if self.objects.views[&view].implementations.len() == 1
                    && let Some(shape) =
                        self.objects.views[&view].implementations.keys().next()
                    && let Some(header) = self.objects.layout_header_domain(*shape).singleton() =>
            {
                return Ok(self
                    .literal(ScalarKind::Boolean, headers.contains(&header).to_string())
                    .into());
            }
            Some(PayloadKind::Object(actual)) => ensure!(
                self.objects
                    .layout_headers(actual)
                    .iter()
                    .any(|header| headers.contains(header)),
                "header is outside the layout"
            ),
            Some(PayloadKind::View(view)) => ensure!(
                self.objects.views[&view]
                    .implementations
                    .keys()
                    .any(|shape| self
                        .objects
                        .layout_headers(*shape)
                        .iter()
                        .any(|header| headers.contains(header))),
                "header is outside the interface view"
            ),
            _ => bail!("view discriminator requires an interface handle"),
        }
        let actual = self.read_header_slot();
        let index = self.int32_literal(SHAPE_HEADER_OFFSET);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            actual,
        );
        let result = self.temporary(ScalarKind::Boolean);
        // Why jumps and not an or of the comparisons: the only boolean operations are the
        // short-circuit ones, which the lowering of `||` writes as jumps as well.
        self.slots.conditional_results.insert(result.slot);
        let end = self.label();
        for (index, header) in headers.iter().enumerate() {
            let expected = self.header_slot(*header);
            self.abi_extern(
                KnownExtern::UIntEq.signature(),
                &[actual, expected],
                result.slot,
            );
            if index + 1 < headers.len() {
                let next = self.label();
                self.push(result.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(next));
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&next);
            }
        }
        self.mark(&end);
        Ok(result.into())
    }

    pub(super) fn header_slot(&mut self, header: HeaderId) -> SlotId {
        let number = self.header_numbers.number(header);
        self.header_number_slot(number)
    }
    /// A cell that receives the header read from an object. Its initial value is no header.
    pub(super) fn read_header_slot(&mut self) -> SlotId {
        self.header_number_slot(0)
    }
    pub(super) fn header_number_slot(&mut self, number: u32) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__object_shape_{}", slot.0),
            ty: "SystemUInt32".into(),
            initializer: Some(number.to_string()),
        });
        slot
    }
    fn shape_header_slot(&mut self, shape: ShapeId) -> SlotId {
        let header = self.objects.headers[&shape];
        self.header_slot(header)
    }
    /// The header of an object whose layout has two, by the value its discriminator holds. A
    /// literal discriminator is decided here, any other value when the object is built.
    /// Why when it is built and not when it is read: the header of an object never changes, and a
    /// read that tells the arms apart is one comparison.
    fn initialize_valued_header(
        &mut self,
        receiver: ObjectHandle,
        shape: ShapeId,
        valued: &ValuedHeaders,
        tag: Value,
        literal: Option<bool>,
    ) -> Result<()> {
        let own = self.shape_header_slot(shape);
        let other = self.header_slot(self.objects.other_header(shape));
        if let Some(is_own) = literal {
            self.object_set(
                receiver,
                SHAPE_HEADER_OFFSET,
                if is_own { own } else { other },
            );
            return Ok(());
        }
        let is_own = if valued.own {
            tag.plain()?
        } else {
            let falsy = self.literal(ScalarKind::Boolean, "false".into());
            self.scalar_binary(BinaryOperator::StrictEquality, tag.plain()?, falsy)?
        };
        let is_other = self.label();
        let end = self.label();
        self.push(is_own.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(is_other));
        self.object_set(receiver, SHAPE_HEADER_OFFSET, own);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&is_other);
        self.object_set(receiver, SHAPE_HEADER_OFFSET, other);
        self.mark(&end);
        Ok(())
    }
    fn initialize_object_header(&mut self, receiver: ObjectHandle, shape: ShapeId) {
        // Why no number for a shape nothing dispatches on: the cell is read only to tell the
        // classes of a view apart.
        let value = if self.dispatches_by_header(shape) || self.objects.owner_reference(shape) {
            self.shape_header_slot(shape)
        } else {
            return;
        };
        if self.fixed_object(receiver).is_some() {
            // Why the handle holds the header: the fixed cells keep every field, but a view of
            // several classes tells them apart by the header it reads from the handle.
            if self.dispatches_by_header(shape) {
                // Why once: the header of a class never changes, and the handle is the one every
                // instance of the class shares.
                let built = self.heap_cell("fixed_handle_built", "SystemBoolean");
                let build = self.label();
                let end = self.label();
                self.push(built);
                self.buffer.code.push(Instruction::JumpIfFalse(build));
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&build);
                let handle = receiver.slot;
                let one = self.int32_literal(1);
                self.abi_extern(KnownExtern::ObjectCtor.signature(), &[one.0], handle);
                let zero = self.int32_literal(SHAPE_HEADER_OFFSET);
                self.abi_void(KnownExtern::ObjectSet.signature(), &[handle, zero.0, value]);
                let yes = self.literal(ScalarKind::Boolean, "true".into());
                self.copy(yes.slot, built);
                self.mark(&end);
            }
            return;
        }
        self.object_set(receiver, SHAPE_HEADER_OFFSET, value);
    }

    /// The final cell belongs to the actual allocation, outside the source fields.
    fn owner_descriptor_size(&self, shape: ShapeId, fields: usize) -> Result<i32> {
        let size = object_layout_size(fields)?;
        if !self.objects.owner_reference(shape) {
            return Ok(size);
        }
        ensure!(
            !self.objects.valued.contains_key(&shape)
                && !self.objects.instance_copies.contains_key(&shape)
                && !self
                    .objects
                    .instance_copies
                    .values()
                    .any(|&source| source == shape)
                && self
                    .objects
                    .shapes
                    .get(&shape)
                    .is_some_and(|layout| layout.len() == fields),
            "owner reference requires one concrete layout"
        );
        size.checked_add(2)
            .ok_or_else(|| ConstructionRefusal::ObjectLayoutIsTooLarge.error())
    }

    fn stamp_completed_owner_reference(&mut self, receiver: ObjectHandle, shape: ShapeId) {
        if self.objects.owner_reference(shape) {
            let cookie = self.owner_reference_cookie();
            let stamp = field_payload_offset(self.objects.shapes[&shape].len());
            self.object_set(receiver, stamp, cookie);
        }
    }

    /// A private zero-length array identifies this specific program lifetime. It is
    /// never copied into a source field or reconstructed from a class or shape id.
    fn owner_reference_cookie(&mut self) -> SlotId {
        let cookie = self
            .storage
            .owner_reference_cookie
            .expect("owner-bound layouts reserve a cookie before roots");
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cookie, null],
            absent.slot,
        );
        let ready = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(ready));
        let zero = self.int32_literal(0);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[zero.0], cookie);
        self.mark(&ready);
        cookie
    }

    /// Convert between a completed local allocation and its opaque wire reference.
    /// Validate the lifetime cookie before reading the nominal header or any field.
    pub(super) fn owner_reference_value(
        &mut self,
        layout: hir::OwnerReferenceLayout,
        resolve: bool,
        value: Value,
        owner: Option<Value>,
    ) -> Result<Value> {
        let shapes: Vec<_> = match layout {
            hir::OwnerReferenceLayout::Shape(shape) => vec![shape],
            hir::OwnerReferenceLayout::View(view) => self.objects.views[&view]
                .implementations
                .keys()
                .copied()
                .collect(),
        };
        ensure!(
            !shapes.is_empty()
                && shapes
                    .iter()
                    .all(|shape| self.objects.owner_reference(*shape)),
            "owner reference lacks a registered allocation layout"
        );
        let local = layout.local_type();
        let wire = typeudon_hir::owner_reference_wire_type();
        let expected = if resolve { wire } else { local };
        // The shared read analysis can prove that a receiving slot is null.
        // It has no physical payload, but is still a guest-invalid reference.
        if resolve && value.ty == ValueType::NULL {
            let output = self.allocate(local);
            self.raise_invalid_owner_reference()?;
            return Ok(output);
        }
        ensure!(
            value.ty.present() == expected && !value.ty.undefined,
            "owner reference has an incompatible carrier"
        );
        let invalid = self.label();
        let done = self.label();
        // A tagged absent value can retain an earlier reference in its payload.
        // Consult the ordinary nullable authority before probing that payload.
        if value.ty.nullable() {
            let present = self.is_present(value);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        }
        let slot = value.slot();
        let null = self.null_object();
        let test = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[slot, null],
            test.slot,
        );
        let present = self.label();
        self.push(test.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        self.buffer.code.push(Instruction::Jump(invalid));
        self.mark(&present);
        let authenticated = self.label();
        let owner = if let Some(owner) = owner {
            if owner.ty.payload.is_none() {
                self.buffer.code.push(Instruction::Jump(invalid));
                None
            } else {
                if owner.ty.nullable() {
                    let present = self.is_present(owner);
                    self.push(present.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(invalid));
                }
                Some(owner.slot())
            }
        } else {
            None
        };
        self.authenticate_owner_descriptor(slot, &shapes, owner, resolve, invalid, authenticated)?;
        self.mark(&authenticated);
        let output = self.allocate(if resolve { local } else { wire });
        self.copy(slot, output.slot());
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&invalid);
        self.raise_invalid_owner_reference()?;
        self.mark(&done);
        Ok(output)
    }

    /// The existing class-view layout supplies the possible concrete descriptors.
    /// Select a possible physical size, check its lifetime stamp, and only then
    /// compare the header with the actual implementations of that size.
    fn authenticate_owner_descriptor(
        &mut self,
        slot: SlotId,
        shapes: &[ShapeId],
        owner: Option<SlotId>,
        resolve: bool,
        invalid: LabelId,
        authenticated: LabelId,
    ) -> Result<()> {
        let mut by_size = std::collections::BTreeMap::<i32, Vec<ShapeId>>::new();
        for &shape in shapes {
            let size = self.owner_descriptor_size(shape, self.objects.shapes[&shape].len())?;
            by_size.entry(size).or_default().push(shape);
        }
        let actual_size = self.int32_temporary();
        self.abi_extern(
            KnownExtern::ArrayGetLength.signature(),
            &[slot],
            actual_size.0,
        );
        let cookie = self.owner_reference_cookie();
        let test = self.temporary(ScalarKind::Boolean);
        let stamp = self.boxed_slot();
        let actual_header = self.read_header_slot();
        for (size, mut shapes) in by_size {
            shapes.sort_unstable_by_key(|shape| shape.0);
            let next_size = self.label();
            let expected_size = self.int32_literal(size);
            self.abi_extern(
                KnownExtern::IntEq.signature(),
                &[actual_size.0, expected_size.0],
                test.slot,
            );
            self.push(test.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next_size));
            self.raw_object_get(slot, size - 2, stamp);
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[stamp, cookie],
                test.slot,
            );
            self.push(test.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
            self.raw_object_get(slot, SHAPE_HEADER_OFFSET, actual_header);
            for shape in shapes {
                let next_shape = self.label();
                let expected_header = self.shape_header_slot(shape);
                self.abi_extern(
                    KnownExtern::UIntEq.signature(),
                    &[actual_header, expected_header],
                    test.slot,
                );
                self.push(test.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(next_shape));
                if let Some(owner) = owner {
                    if resolve {
                        self.raw_object_get(slot, size - 1, stamp);
                        self.abi_extern(
                            KnownExtern::ReferenceEquals.signature(),
                            &[stamp, owner],
                            test.slot,
                        );
                        self.push(test.slot);
                        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
                    } else {
                        let owner_index = self.int32_literal(size - 1);
                        self.abi_void(
                            KnownExtern::ObjectSet.signature(),
                            &[slot, owner_index.0, owner],
                        );
                    }
                }
                self.buffer.code.push(Instruction::Jump(authenticated));
                self.mark(&next_shape);
            }
            self.buffer.code.push(Instruction::Jump(invalid));
            self.mark(&next_size);
        }
        self.buffer.code.push(Instruction::Jump(invalid));
        Ok(())
    }

    /// The transport-only view holds the original descriptor, not a second
    /// record. Its owner metadata is checked against the separately received handle.
    pub(super) fn receive_owner_reference(
        &mut self,
        view: ViewId,
        owner: Value,
        wire: Value,
    ) -> Result<Value> {
        ensure!(
            self.objects.remote_reference_views.contains(&view),
            "no remote reference view"
        );
        if wire.ty.payload.is_none() || owner.ty.payload.is_none() {
            let output = self.allocate(ValueType::view(view));
            self.raise_invalid_owner_reference()?;
            return Ok(output);
        }
        ensure!(
            wire.ty.present() == hir::owner_reference_wire_type(),
            "remote reference has the wrong carrier"
        );
        let invalid = self.label();
        let done = self.label();
        if owner.ty.nullable() {
            let present = self.is_present(owner);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        }
        let stored = self.read_remote_owner_metadata(wire, invalid);
        let matched = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[stored, owner.slot()],
            matched.slot,
        );
        self.push(matched.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        let output = self.allocate(ValueType::view(view));
        self.copy(wire.slot(), output.slot());
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&invalid);
        self.raise_invalid_owner_reference()?;
        self.mark(&done);
        Ok(output)
    }

    fn remote_reference_operand(&self, view: ViewId, value: Value) -> bool {
        self.objects.remote_reference_views.contains(&view)
            && !value.ty.undefined
            && match value.ty.payload {
                Some(PayloadKind::View(found)) => found == view,
                Some(PayloadKind::Object(shape)) => self.objects.views[&view]
                    .implementations
                    .contains_key(&shape),
                _ => false,
            }
    }

    pub(super) fn remote_reference_owner(
        &mut self,
        view: ViewId,
        kind: NativeKind,
        value: Value,
    ) -> Result<Value> {
        ensure!(
            self.remote_reference_operand(view, value),
            "remote owner read lacks transport view"
        );
        let invalid = self.label();
        let done = self.label();
        let stored = self.read_remote_owner_metadata(value, invalid);
        let output = self.allocate(ValueType::native(kind));
        self.copy(stored, output.slot());
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&invalid);
        self.raise_invalid_owner_reference()?;
        self.mark(&done);
        Ok(output)
    }

    pub(super) fn remote_reference_token(&mut self, view: ViewId, value: Value) -> Result<Value> {
        ensure!(
            self.remote_reference_operand(view, value),
            "remote token read requires a transport view"
        );
        let output = self.allocate(hir::owner_reference_wire_type());
        if value.ty.nullable() {
            let present = self.is_present(value);
            let invalid = self.label();
            let done = self.label();
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
            self.copy(value.slot(), output.slot());
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&invalid);
            self.raise_invalid_owner_reference()?;
            self.mark(&done);
        } else {
            self.copy(value.slot(), output.slot());
        }
        Ok(output)
    }

    /// A remote holder never knows the concrete source layout. The trailing
    /// owner cell is common to the family; no source field or header is read here.
    fn read_remote_owner_metadata(&mut self, value: Value, invalid: LabelId) -> SlotId {
        if value.ty.nullable() {
            let present = self.is_present(value);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        }
        let slot = value.slot();
        let test = self.temporary(ScalarKind::Boolean);
        let null = self.null_object();
        let present = self.label();
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[slot, null],
            test.slot,
        );
        self.push(test.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        self.buffer.code.push(Instruction::Jump(invalid));
        self.mark(&present);
        let length = self.int32_temporary();
        let minimum = self.int32_literal(3);
        self.abi_extern(KnownExtern::ArrayGetLength.signature(), &[slot], length.0);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[length.0, minimum.0],
            test.slot,
        );
        self.push(test.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        let index = self.int32_temporary();
        let one = self.int32_literal(1);
        self.abi_extern(KnownExtern::IntSub.signature(), &[length.0, one.0], index.0);
        let stored = self.boxed_slot();
        self.abi_extern(KnownExtern::ObjectGet.signature(), &[slot, index.0], stored);
        let present = self.label();
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[stored, null],
            test.slot,
        );
        self.push(test.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        self.buffer.code.push(Instruction::Jump(invalid));
        self.mark(&present);
        stored
    }

    fn raise_invalid_owner_reference(&mut self) -> Result<()> {
        let message = self.literal(
            ScalarKind::String,
            "invalid owner-bound allocation reference".into(),
        );
        let error = self.language_error("TypeError", message);
        self.capture_exception(error)?;
        self.raise()
    }

    /// Whether a view of several classes lists `shape`, so a call through it reads its header.
    /// Why `view_is` reads no other header: a view of one class is decided without it, and an
    /// object of a layout with two headers is built by `initialize_valued_header`.
    fn dispatches_by_header(&self, shape: ShapeId) -> bool {
        let class = self.objects.copied_class(shape);
        self.objects.views.values().any(|view| {
            view.implementations.len() > 1
                && (view.implementations.contains_key(&shape)
                    || view.implementations.contains_key(&class))
        })
    }

    /// Keep the generic carrier metadata: COPY from an array slot can change the
    /// destination's runtime type, so use the Object-returning array getter.
    /// Allocate the actual descriptor through a typed temporary, then transfer the
    /// identity through a generic carrier when that is the destination's ABI.
    pub(super) fn initialize_descriptor(&mut self, destination: SlotId, length: SlotId) {
        let generic = self.buffer.heap[destination.0].ty == SlotType::OBJECT;
        let typed = if generic {
            self.object_slot()
        } else {
            destination
        };
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length], typed);
        if generic {
            let value = self.generic_object_reference(typed);
            self.copy(value, destination);
        }
    }

    pub(super) fn generic_object_reference(&mut self, source: SlotId) -> SlotId {
        let box_slot = self.object_slot();
        let one = self.int32_literal(1);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[one.0], box_slot);
        let zero = self.int32_literal(0);
        self.abi_void(
            KnownExtern::ObjectSet.signature(),
            &[box_slot, zero.0, source],
        );
        let output = self.boxed_slot();
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[box_slot, zero.0],
            output,
        );
        output
    }

    pub(super) fn object_slot(&mut self) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__object_value_{}", slot.0),
            ty: "SystemObjectArray".into(),
            initializer: None,
        });
        slot
    }
    pub(super) fn object_value(&self, receiver: ObjectHandle) -> Result<Value> {
        let ObjectLayout::Ready(shape) = receiver.layout else {
            // Why not publish early: the shape is final only once construction ends, and a
            // callee that reads a field it was handed through `this` would read it under a type
            // the initializer has not yet established. Proving the callee never reads the object
            // needs an interprocedural escape analysis.
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ThisCannotBePassedAsAValue,
                format_args!(
                    "`this` cannot be passed as a value during construction (in a field initializer, or before the constructor has assigned every field); pass it after every field is assigned"
                ),
            ));
        };
        Ok(Value {
            ty: ValueType::object(shape),
            payload: Some(receiver.slot),
            tag: None,
            array_bounds: ArrayBounds::UNKNOWN,
            array_density: ArrayDensity::Unknown,
        })
    }
    /// Publishes the object under construction as the receiver of a call of `callee`.
    ///
    /// Every field has to be initialized, except the ones `callee` assigns before anything it runs
    /// can read the receiver (`analysis::constructor_flow::assigned_before_reading`): its
    /// stores initialize them, and none of its earlier statements observes them. Why not any
    /// callee: a callee that reads a field still holding the allocation's placeholder would read
    /// it under the declared type. Why the arguments must not reach the receiver: they run after
    /// the publication and could read such a field first.
    pub(super) fn publish_constructor_receiver(
        &mut self,
        callee: FunctionId,
        arguments: &[Expr],
    ) -> Result<Value> {
        let callee_id = callee;
        let callee = &self.program.functions[&callee_id];
        let independent = analysis::constructor_flow::independent_call(callee, arguments);
        let assigned = if independent {
            analysis::constructor_flow::assigned_before_reading(
                &self.program.functions,
                &[&callee.body.statements],
            )
        } else {
            HashSet::default()
        };
        // Why only an independent call: the arguments and defaults run after the publication
        // and could read a field that is still pending.
        let reach = if independent {
            analysis::constructor_effects::field_reach_of_function(
                &self.program.functions,
                callee_id,
            )
        } else {
            None
        };
        self.publish_receiver(&assigned, reach.as_ref())
    }
    /// Publishes the receiver to a value that only holds it (`this` as a captured variable of a
    /// function value), when `statements` begin with the store of that value into a field. Every
    /// field has to be initialized or be assigned by these statements before anything can read
    /// the receiver, since nothing can call the value before then.
    pub(super) fn publish_held_receiver(&mut self, statements: &[Stmt]) -> Result<Option<Value>> {
        let Some(readiness) = self.storage.readiness.as_ref() else {
            return Ok(None);
        };
        let Some(StmtKind::Eval(store)) = statements.first().map(|statement| &statement.kind)
        else {
            return Ok(None);
        };
        let ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target:
                Place::Field {
                    target: FieldTarget::Object { .. },
                    receiver,
                },
            value,
        } = &analysis::constructor_effects::without_upcasts(store).kind
        else {
            return Ok(None);
        };
        if !readiness.body_started
            || !readiness.live
            || !receiver
                .as_ref()
                .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
            || !analysis::constructor_effects::holds_receiver(&self.program.functions, value)
        {
            return Ok(None);
        }
        let fields = self.methods[&readiness.constructor]
            .object_fields
            .as_ref()
            .expect("constructor fields");
        let assigned = analysis::constructor_flow::assigned_before_reading(
            &self.program.functions,
            &[statements],
        );
        let fields: HashSet<usize> = fields
            .iter()
            .enumerate()
            .filter(|(_, field)| assigned.contains(&field.identity))
            .map(|(index, _)| index)
            .collect();
        // The stores that follow initialize these, so they stay pending until then.
        let pending: Vec<usize> = fields
            .into_iter()
            .filter(|index| !readiness.initialized.contains(index))
            .collect();
        let value = self.publish_receiver(&assigned, None)?;
        let readiness = self
            .storage
            .readiness
            .as_mut()
            .expect("constructor readiness");
        for index in pending {
            readiness.initialized.remove(&index);
        }
        Ok(Some(value))
    }
    /// Marks the receiver published, given the fields that are assigned before anything can read
    /// it and what the code it is handed to can reach.
    fn publish_receiver(
        &mut self,
        assigned: &HashSet<FieldId>,
        reach: Option<&analysis::constructor_effects::FieldReach>,
    ) -> Result<Value> {
        let readiness = self
            .storage
            .readiness
            .as_mut()
            .expect("constructor readiness");
        let fields = self.methods[&readiness.constructor]
            .object_fields
            .as_ref()
            .expect("constructor fields");
        if !readiness.body_started {
            if !readiness.in_field_initializer {
                return Err(
                    ConstructionRefusal::ConstructorMethodPublicationRequiresTheConstructorBody
                        .error(),
                );
            }
            if !(readiness.live
                && reach.is_some_and(|reach| {
                    analysis::constructor_effects::field_initializer_call_reaches_only_ready(
                        fields,
                        &readiness.initialized,
                        reach,
                    )
                }))
            {
                return Err(
                    ConstructionRefusal::ConstructorMethodPublicationRequiresEveryFieldInitialized
                        .error(),
                );
            }
            let shape = self
                .objects
                .constructors
                .iter()
                .find_map(|(shape, constructor)| {
                    (*constructor == readiness.constructor).then_some(*shape)
                })
                .expect("Ready constructor shape");
            return self.completed_ready_object(shape);
        }
        let initialized_by_callee: Vec<usize> = fields
            .iter()
            .enumerate()
            .filter(|(index, field)| {
                !readiness.initialized.contains(index) && assigned.contains(&field.identity)
            })
            .map(|(index, _)| index)
            .collect();
        // Why a field the callee cannot reach may stay pending: ECMAScript runs the initialisers
        // of a class when the call of its base constructor returns, so the base constructor never
        // observes them, and the store that follows the call initialises them here.
        let unreached = |index: usize, field: FieldId| {
            !readiness.initialized.contains(&index)
                && !initialized_by_callee.contains(&index)
                && reach.is_some_and(|reach| !reach.reads.contains(&field))
        };
        let pending = fields
            .iter()
            .enumerate()
            .filter(|(index, field)| unreached(*index, field.identity))
            .count();
        if !readiness.live
            || readiness.initialized.len() + initialized_by_callee.len() + pending
                != readiness.required.len()
        {
            return Err(
                ConstructionRefusal::ConstructorMethodPublicationRequiresEveryFieldInitialized
                    .error(),
            );
        }
        readiness.initialized.extend(initialized_by_callee);
        readiness.published = true;
        let shape = self
            .objects
            .constructors
            .iter()
            .find_map(|(shape, constructor)| {
                (*constructor == readiness.constructor).then_some(*shape)
            })
            .expect("Ready constructor shape");
        self.completed_ready_object(shape)
    }
    pub(super) fn ready_this_value(&mut self) -> Result<Value> {
        if let Some(value) = &self.storage.held_receiver {
            return Ok(*value);
        }
        // An object whose fields are all assigned reads as a finished one to whatever takes it.
        if self
            .storage
            .readiness
            .as_ref()
            .is_some_and(|readiness| readiness.body_started && readiness.complete_fields())
        {
            return self.publish_receiver(&HashSet::default(), None);
        }
        let receiver = self
            .storage
            .object_receiver
            .ok_or_else(|| ConstructionRefusal::ThisHasNoObjectToStandForItHere.error())?;
        self.object_value(receiver)
    }
    pub(super) fn completed_ready_object(&self, shape: ShapeId) -> Result<Value> {
        let receiver = self
            .storage
            .object_receiver
            .ok_or_else(|| anyhow::anyhow!("constructor receiver missing"))?;
        self.object_value(ObjectHandle {
            layout: ObjectLayout::Ready(shape),
            ..receiver
        })
    }
    /// A constructor's actual normal return has finished the allocation. Earlier
    /// receiver publication is not a completed owner-reference capability.
    pub(super) fn completed_constructed_object(&mut self, shape: ShapeId) -> Result<Value> {
        let value = self.completed_ready_object(shape)?;
        if self.objects.owner_reference(shape) {
            let receiver = self.handle_from_value(value, shape)?;
            self.stamp_completed_owner_reference(receiver, shape);
        }
        Ok(value)
    }

    pub(super) fn symbolic_ready_object(&mut self, shape: ShapeId) -> ObjectHandle {
        ObjectHandle {
            layout: ObjectLayout::Ready(shape),
            slot: self.object_slot(),
        }
    }
    pub(super) fn record_literal(
        &mut self,
        shape: ShapeId,
        values: &[RecordItem],
        literal_id: ExprId,
    ) -> Result<Value> {
        let fields = self
            .objects
            .shapes
            .get(&shape)
            .ok_or_else(|| anyhow::anyhow!("record shape missing"))?;
        let count = self.owner_descriptor_size(shape, fields.len())?;
        let slot = self.object_slot();
        let size = self.int32_literal(count);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size.0], slot);
        // This fresh descriptor is not exposed until all initializers complete.
        // Keep the enclosing method's receiver while evaluating property values.
        let receiver = ObjectHandle {
            layout: ObjectLayout::Ready(shape),
            slot,
        };
        let valued = self.objects.valued.get(&shape).cloned();
        if valued.is_none() {
            self.initialize_object_header(receiver, shape);
        }
        let mut initialized = HashMap::default();
        let mut presence = HashMap::default();
        // Where a property's presence flag comes from, for `PresentUndefined`. A property with no
        // entry is present, so its value may be `undefined`.
        let mut presence_origin: HashMap<FieldId, PresenceOrigin> = HashMap::default();
        let built = Holder::Expr(literal_id);
        for item in values {
            match item {
                RecordItem::Field(identity, expression) => {
                    initialized.insert(*identity, self.expression(expression)?);
                    presence.remove(identity);
                    presence_origin.remove(identity);
                }
                RecordItem::Presence(identity, expression) => {
                    presence.insert(*identity, self.expression(expression)?);
                    presence_origin.insert(
                        *identity,
                        PresenceOrigin {
                            written: !matches!(
                                expression.kind,
                                ExprKind::Literal(Literal::Boolean(false))
                            ),
                            copied: Vec::new(),
                        },
                    );
                }
                RecordItem::Spread {
                    value,
                    shape: source_shape,
                    fields: pairs,
                } => {
                    let source = self.expression(value)?;
                    // Validate even an empty spread: source annotations cannot
                    // reinterpret a class or nullable value as a data record.
                    self.handle_from_value(source, *source_shape)?;
                    for (from, to) in pairs {
                        let place =
                            self.projected_object_place(Some(source), *source_shape, *from, false)?;
                        let optional = self
                            .objects
                            .optional_fields
                            .contains(&(*source_shape, *from));
                        let earlier = initialized.get(to).copied().filter(|_| optional);
                        let loaded = self.load_object_field(place);
                        let Some(earlier) = earlier else {
                            initialized.insert(*to, loaded);
                            if optional {
                                presence.insert(*to, self.object_property_presence(place).into());
                                presence_origin.insert(
                                    *to,
                                    PresenceOrigin {
                                        written: false,
                                        copied: vec![(
                                            (*source_shape, *from),
                                            Holder::Expr(value.id),
                                        )],
                                    },
                                );
                            } else {
                                presence.remove(to);
                                presence_origin.remove(to);
                            }
                            continue;
                        };
                        let target = fields
                            .iter()
                            .find(|field| field.identity() == *to)
                            .ok_or_else(|| anyhow::anyhow!("spread target field missing"))?;
                        let (target_ty, _) = target.writable_value()?;
                        let present = self.object_property_presence(place);
                        if !target_ty.undefined && loaded.ty.undefined {
                            self.facts
                                .present_undefined
                                .unrepresentable((*source_shape, *from));
                        }
                        let merged = self.spread_merge(earlier, loaded, present, target_ty)?;
                        initialized.insert(*to, merged);
                        // An earlier absent property stays absent unless the spread has it.
                        if let Some(before) = presence.get(to).copied() {
                            let joined = self.allocate(ValueType::plain(ScalarKind::Boolean));
                            self.copy_value(before, joined)?;
                            let keep = self.label();
                            self.push(present.slot);
                            self.buffer.code.push(Instruction::JumpIfFalse(keep));
                            let yes = self.literal(ScalarKind::Boolean, "true".into());
                            self.copy_value(yes.into(), joined)?;
                            self.mark(&keep);
                            presence.insert(*to, joined);
                            if let Some(origin) = presence_origin.get_mut(to) {
                                origin
                                    .copied
                                    .push(((*source_shape, *from), Holder::Expr(value.id)));
                            }
                        }
                    }
                }
            }
        }
        // Why not an authored rule: lowering gives every record literal every field of its
        // contract, including omitted optional fields, so a missing field here is a build defect.
        ensure!(
            initialized.len() == fields.len(),
            "record must initialize every field"
        );
        if let Some(valued) = &valued {
            let tag = *initialized
                .get(&valued.field)
                .ok_or_else(|| anyhow::anyhow!("a valued layout lists its discriminator"))?;
            // Why the last property: a repeated key keeps its final value.
            // Why not with a spread: it may write the discriminator after the literal does.
            let spread = values
                .iter()
                .any(|item| matches!(item, RecordItem::Spread { .. }));
            let literal = values
                .iter()
                .filter(|_| !spread)
                .rev()
                .find_map(|item| match item {
                    RecordItem::Field(identity, expression) if *identity == valued.field => {
                        Some(match &expression.kind {
                            ExprKind::Literal(Literal::Boolean(flag)) => Some(*flag == valued.own),
                            _ => None,
                        })
                    }
                    _ => None,
                })
                .flatten();
            self.initialize_valued_header(receiver, shape, valued, tag, literal)?;
        }
        for (index, field) in fields.iter().enumerate() {
            let value = initialized
                .remove(&field.identity())
                .ok_or_else(|| anyhow::anyhow!("record field missing"))?;
            let (ty, _) = field.writable_value()?;
            let place = ObjectPlace {
                receiver,
                ordinal: index,
                ty,
                mutable: true,
                tag_stored: false,
                holder: Holder::Anywhere,
            };
            let key = (shape, field.identity());
            let omitted = presence_origin
                .get(&field.identity())
                .is_some_and(|origin| !origin.written && origin.copied.is_empty());
            if value.ty.undefined && self.objects.optional_fields.contains(&key) {
                match presence_origin.remove(&field.identity()) {
                    None => self.facts.present_undefined.store(key, built),
                    Some(origin) => {
                        if origin.written {
                            self.facts.present_undefined.store(key, built);
                        }
                        if !origin.written && origin.copied.is_empty() {
                            self.facts.present_undefined.leave_absent(key, built);
                        }
                        for from in origin.copied {
                            self.facts.present_undefined.copy(from, (key, built));
                        }
                    }
                }
            }
            let presence = match presence.remove(&field.identity()) {
                None => Presence::Present,
                Some(flag) => {
                    let flag = presence_flag(place, flag)?;
                    if omitted {
                        Presence::Absent
                    } else {
                        Presence::When(flag)
                    }
                }
            };
            self.write_object_field(place, value, presence)?;
        }
        self.stamp_completed_owner_reference(receiver, shape);
        self.object_value(receiver)
    }
    /// The value a later spread leaves in a field whose source is optional: the earlier value when
    /// the spread's object lacks the property, otherwise the property. Why a halt for a present
    /// `undefined` that the field's type cannot hold: Node stores it, and no slot of this type can,
    /// so the program would read a value its declared type excludes. The halt is unreachable in a
    /// program that compiles: `PresentUndefined` rejects a program that can leave the source
    /// property present with `undefined`.
    fn spread_merge(
        &mut self,
        earlier: Value,
        loaded: Value,
        present: ScalarValue,
        target: ValueType,
    ) -> Result<Value> {
        let result = self.allocate(target);
        self.copy_value(earlier, result)?;
        let keep = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(keep));
        if !target.undefined && loaded.ty.undefined {
            let tag = self.tag(loaded);
            let undefined = self.tag_literal(2);
            let is_undefined = self.tags_equal(tag, undefined);
            let fine = self.label();
            self.push(is_undefined.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(fine));
            self.halt();
            self.mark(&fine);
        }
        let mut narrowed = loaded;
        if !target.undefined {
            narrowed.ty.undefined = false;
        }
        if !target.tagged() {
            narrowed.tag = None;
        }
        self.copy_value(narrowed, result)?;
        self.mark(&keep);
        Ok(result)
    }
    pub(super) fn ready_construct(&mut self, shape: ShapeId, arguments: &[Value]) -> Result<Value> {
        if let Some(constructor) = self.objects.constructors.get(&shape).copied() {
            self.invoke(constructor, arguments.to_vec())?
                .ok_or_else(|| anyhow::anyhow!("constructor did not produce Ready object"))
        } else {
            ensure!(
                arguments.is_empty(),
                "implicit constructors accept no arguments"
            );
            let receiver = self.allocate_ready_object(shape)?;
            self.object_value(receiver)
        }
    }
    pub(super) fn handle_from_value(&self, value: Value, shape: ShapeId) -> Result<ObjectHandle> {
        require_present(value)?;
        // Why a refusal: a view-typed receiver of a class's field is a value TypeScript narrowed
        // by `instanceof` that the lowering did not project (a tuple element, for one).
        if !(!matches!(value.ty.payload, Some(PayloadKind::View(_)))) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AGetterOrAnElementReadNarrowed,
                format_args!(
                    "a getter or an element read narrowed by instanceof to a class cannot be read as that class: test a local copy of it"
                ),
            ));
        };
        ensure!(
            value.ty == ValueType::object(shape),
            "object receiver has the wrong actual shape"
        );
        Ok(ObjectHandle {
            layout: ObjectLayout::Ready(shape),
            slot: value.slot(),
        })
    }
    pub(super) fn initialize_object(
        &mut self,
        constructor: FunctionId,
        fields: &[ObjectField],
    ) -> Result<()> {
        let shape = self.methods[&constructor]
            .object_shape
            .expect("constructor shape");
        // Why not an authored rule: valued layouts are interned record shapes, while a class
        // constructor's shape is its declaration identity, so no authored constructor has one.
        ensure!(
            !self.objects.valued.contains_key(&shape),
            "only a record literal builds an object whose header is chosen by its discriminator"
        );
        let receiver = if let Some(fixed) = self.storage.fixed_objects.get(&shape) {
            let receiver = ObjectHandle {
                layout: ObjectLayout::Initializing(constructor),
                slot: fixed.handle,
            };
            self.initialize_object_header(receiver, shape);
            receiver
        } else {
            let length = self.owner_descriptor_size(shape, fields.len())?;
            let slot = SlotId(self.buffer.heap.len());
            self.buffer.heap.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__object_{}", slot.0),
                ty: "SystemObjectArray".into(),
                initializer: None,
            });
            let length = self.int32_literal(length);
            self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length.0], slot);
            let receiver = ObjectHandle {
                layout: ObjectLayout::Initializing(constructor),
                slot,
            };
            self.initialize_object_header(receiver, shape);
            receiver
        };
        self.storage.object_receiver = Some(receiver);
        // The loop below stores every field's tag, so the undefined marker is only observable
        // by an initializer that can reach the receiver.
        let initializers_reach = fields
            .iter()
            .filter_map(|field| field.initializer.as_ref())
            .any(|initializer| {
                !analysis::constructor_effects::leaves_object_alone(
                    &self.program.functions,
                    initializer,
                )
            });
        if initializers_reach {
            let undefined = self.tag_literal(2);
            for index in 0..fields.len() {
                self.object_set(receiver, field_tag_offset(index), undefined);
            }
        }
        // With no undefined marker to protect, a field the constructor body assigns first needs no
        // marker of its own: that assignment writes the whole cell.
        let assigned_first = if initializers_reach {
            HashSet::default()
        } else {
            assigned_before_observed(
                &self.program.functions,
                &self.facts.local_presence,
                &self.program.functions[&constructor],
            )
        };
        for (index, field) in fields.iter().enumerate() {
            if field.initializer.is_none() && assigned_first.contains(&field.identity) {
                continue;
            }
            if field.assigned_later {
                if let Some(readiness) = &mut self.storage.readiness {
                    readiness.initialized.insert(index);
                }
                continue;
            }
            if let Some(readiness) = &mut self.storage.readiness {
                readiness.in_field_initializer = true;
            }
            let value = match &field.initializer {
                Some(expression)
                    if self.storage.readiness.as_ref().is_some_and(|state| {
                        state.live
                            && !state.published
                            && !self.storage.fixed_objects.contains_key(&shape)
                            && analysis::constructor_effects::final_receiver_store(
                                &self.facts.index,
                                constructor,
                                index,
                                &state.initialized,
                            )
                    }) =>
                {
                    // Keep the handle local to the store-only allocation. The receiver
                    // itself stays Initializing until the field has been written.
                    self.storage.held_receiver = Some(self.completed_ready_object(shape)?);
                    let result = self.expression(expression);
                    self.storage.held_receiver = None;
                    result
                }
                Some(expression) => self.expression(expression),
                None => Ok(Value::absent(ValueType::UNDEFINED)),
            };
            if let Some(readiness) = &mut self.storage.readiness {
                readiness.in_field_initializer = false;
            }
            let value = value?;
            // Uninitialized fields start undefined even when TypeScript's declared
            // type assumes that the constructor will assign them later.
            let ty = field.ty.join(ValueType::UNDEFINED)?;
            self.store_object_field(
                ObjectPlace {
                    receiver,
                    ordinal: index,
                    ty,
                    mutable: true,
                    tag_stored: false,
                    holder: Holder::Anywhere,
                },
                value,
            )?;
        }
        Ok(())
    }

    pub(super) fn allocate_ready_object(&mut self, shape: ShapeId) -> Result<ObjectHandle> {
        // Why not an authored rule: normalization gives an object helper a default constructor
        // whenever a nested child has a runtime constructor, so ready allocation only sees
        // child shapes without one.
        ensure!(
            !self.objects.constructors.contains_key(&shape),
            "persistent and nested fields require implicit constructors"
        );
        // Why not an authored rule: Ready allocation receives class shapes, never record shapes.
        ensure!(
            !self.objects.valued.contains_key(&shape),
            "only a record literal builds an object whose header is chosen by its discriminator"
        );
        let fields = &self.objects.shapes[&shape];
        let receiver = if let Some(fixed) = self.storage.fixed_objects.get(&shape) {
            ObjectHandle {
                layout: ObjectLayout::Ready(shape),
                slot: fixed.handle,
            }
        } else {
            let size = self.owner_descriptor_size(shape, fields.len())?;
            let slot = SlotId(self.buffer.heap.len());
            self.buffer.heap.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__ready_object_{}", slot.0),
                ty: "SystemObjectArray".into(),
                initializer: None,
            });
            let size = self.int32_literal(size);
            self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size.0], slot);
            ObjectHandle {
                layout: ObjectLayout::Ready(shape),
                slot,
            }
        };
        self.initialize_object_header(receiver, shape);
        for (index, field) in fields.iter().enumerate() {
            match field {
                ReadyField::Scalar(field) => {
                    // Why a Number is built by `number_literal`: its constant is then known, so an
                    // Int32 field takes an Int32 constant and no conversion runs.
                    let value = match (field.kind, u64::from_str_radix(&field.literal, 16)) {
                        (ScalarKind::Number, Ok(bits)) => self.number_literal(f64::from_bits(bits)),
                        _ => self.literal(field.kind, field.literal.clone()),
                    };
                    self.store_object_field(
                        ObjectPlace {
                            receiver,
                            ordinal: index,
                            ty: field.ty,
                            mutable: true,
                            tag_stored: false,
                            holder: Holder::Anywhere,
                        },
                        value.into(),
                    )?;
                }
                ReadyField::ConstructedValue { .. } => {
                    unreachable!("implicit layout contains constructed fields")
                }
                ReadyField::Object(child) => {
                    let child = self.allocate_ready_object(child.shape)?;
                    self.object_set(receiver, field_payload_offset(index), child.slot);
                    let present = self.tag_literal(0);
                    self.object_set(receiver, field_tag_offset(index), present);
                }
            }
        }
        self.stamp_completed_owner_reference(receiver, shape);
        Ok(receiver)
    }

    pub(super) fn initialize_persistent_objects(&mut self) -> Result<()> {
        let previous = std::mem::replace(&mut self.mode.initializing_storage, true);
        let result = self.initialize_persistent_objects_storage();
        self.mode.initializing_storage = previous;
        result
    }
    /// A Vector field initialized by a constant lives in the heap like a scalar literal, so
    /// there is nothing to run once and no guard to pay for.
    fn constant_vector_fields(&mut self) -> HashSet<FieldId> {
        let mut constants = HashSet::default();
        for field in &self.program.fields {
            let FieldInitializer::Runtime(expression) = &field.initializer else {
                continue;
            };
            let place = self.storage.fields[&field.identity].value;
            let width = if place.ty == ValueType::native(NativeKind::Vector3) {
                3
            } else if place.ty == ValueType::native(NativeKind::Vector2) {
                2
            } else {
                continue;
            };
            if place.tag.is_none()
                && let Some(slot) = place.payload
                && let Some(components) = typeudon_hir::constant::singles(expression)
                && components.len() == width
            {
                let bits: Vec<_> = components
                    .iter()
                    .map(|component| format!("{:08x}", component.to_bits()))
                    .collect();
                self.buffer.heap[slot.0].initializer = Some(bits.join(","));
                constants.insert(field.identity);
            }
        }
        constants
    }
    fn initialize_persistent_object(&mut self, field: &PersistentObject) -> Result<()> {
        // A checked constructorless Ready expression allocates its own stable
        // receiver. Its authored origin is retained in HIR, but no shared
        // constructor result frame needs copying at bootstrap.
        let receiver = if let Some(initializer) = field
            .initializer
            .as_ref()
            .filter(|_| field.direct_ready_construction(self.objects).is_none())
        {
            let value = self.expression(initializer)?;
            let receiver = self.handle_from_value(value, field.shape)?;
            // A constructor result lives in a shared frame. Each persistent
            // field needs its own stable slot before the next constructor call.
            self.snapshot_receiver(receiver)
        } else {
            self.allocate_ready_object(field.shape)?
        };
        Arc::make_mut(&mut self.storage.persistent_objects).insert(field.identity, receiver);
        Ok(())
    }
    fn initialize_persistent_objects_storage(&mut self) -> Result<()> {
        let constants = self.constant_vector_fields();
        if self.objects.persistent.is_empty()
            && !self.program.fields.iter().any(|field| {
                matches!(field.initializer, FieldInitializer::Runtime(_))
                    && !constants.contains(&field.identity)
            })
        {
            return Ok(());
        }
        let guard = self.literal(ScalarKind::Boolean, self.optimize_number_inputs.to_string());
        let end = self.label();
        self.push(guard.slot);
        if self.optimize_number_inputs {
            self.buffer.code.push(Instruction::JumpIfFalse(end));
        } else {
            let initialize = self.label();
            self.buffer.code.push(Instruction::JumpIfFalse(initialize));
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&initialize);
        }
        // Field initializers and kept objects are evaluated in declaration order, as
        // ECMAScript evaluates them: each may change what the next one reads.
        let mut kept = self.objects.persistent.iter().peekable();
        for field in &self.program.fields {
            if let FieldInitializer::Runtime(expression) = &field.initializer
                && !constants.contains(&field.identity)
            {
                while let Some(object) = kept.next_if(|object| object.identity.0 < field.identity.0)
                {
                    self.initialize_persistent_object(object)?;
                }
                let value = self.expression(expression)?;
                self.copy_value(value, self.storage.fields[&field.identity].value)?;
            }
        }
        for object in kept {
            self.initialize_persistent_object(object)?;
        }
        let done = self.literal(
            ScalarKind::Boolean,
            (!self.optimize_number_inputs).to_string(),
        );
        self.copy(done.slot, guard.slot);
        self.mark(&end);
        Ok(())
    }

    /// `snapshot` copies the receiver into a cell of its own. A store captures its place before
    /// the right-hand side runs, and a suspension or an assignment in there can change what the
    /// receiver names; a place that is used before anything else runs has nothing in between, so
    /// it keeps the receiver's own cell instead of a new heap cell per access.
    pub(super) fn projected_object_place(
        &mut self,
        value: Option<Value>,
        shape: ShapeId,
        identity: FieldId,
        snapshot: bool,
    ) -> Result<ObjectPlace> {
        let receiver = match value {
            Some(value) => self.handle_from_value(value, shape)?,
            None => self
                .storage
                .object_receiver
                .ok_or_else(|| anyhow::anyhow!("missing object receiver"))?,
        };
        let (index, ty, mutable) = match receiver.layout {
            ObjectLayout::Initializing(constructor) => {
                let fields = self.methods[&constructor]
                    .object_fields
                    .as_ref()
                    .expect("constructor fields");
                let (index, field) = fields
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.identity == identity)
                    .ok_or_else(|| anyhow::anyhow!("field belongs to another object"))?;
                if self
                    .storage
                    .readiness
                    .as_ref()
                    .is_some_and(|state| state.constructor == constructor && state.published)
                {
                    let (ty, mutable) = self.objects.shapes[&shape][index].writable_value()?;
                    (index, ty, mutable)
                } else {
                    (index, field.ty.join(ValueType::UNDEFINED)?, true)
                }
            }
            ObjectLayout::Ready(actual) => {
                ensure!(actual == shape, "object receiver shape mismatch");
                let (index, field) = self.objects.shapes[&shape]
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.identity() == identity)
                    .ok_or_else(|| anyhow::anyhow!("field belongs to another object"))?;
                let (ty, mutable) = field.writable_value()?;
                (index, ty, mutable)
            }
        };
        let tag_stored = matches!(receiver.layout, ObjectLayout::Ready(_));
        let receiver = if snapshot {
            self.snapshot_receiver(receiver)
        } else {
            receiver
        };
        Ok(ObjectPlace {
            holder: Holder::Anywhere,
            receiver,
            ordinal: index,
            ty,
            mutable,
            tag_stored,
        })
    }
    pub(super) fn projected_object_value(
        &mut self,
        value: Option<Value>,
        shape: ShapeId,
        identity: FieldId,
    ) -> Result<Value> {
        let receiver = match value {
            Some(value) => self.handle_from_value(value, shape)?,
            None => self
                .storage
                .object_receiver
                .ok_or_else(|| anyhow::anyhow!("missing object receiver"))?,
        };
        if let ObjectLayout::Ready(actual) = receiver.layout {
            ensure!(actual == shape, "object receiver shape mismatch");
            let (index, field) = self.objects.shapes[&shape]
                .iter()
                .enumerate()
                .find(|(_, field)| field.identity() == identity)
                .ok_or_else(|| anyhow::anyhow!("field belongs to another object"))?;
            if let ReadyField::Object(child) = field {
                let child_shape = child.shape;
                let slot = self.object_slot();
                self.object_get_present(receiver, field_payload_offset(index), slot);
                return self.object_value(ObjectHandle {
                    layout: ObjectLayout::Ready(child_shape),
                    slot,
                });
            }
        }
        let place = self.projected_object_place(value, shape, identity, false)?;
        let mut loaded = self.load_object_field(place);
        // Every array a fixed object's field holds came through an assignment the growth analysis
        // saw, so the class it found for the field is the class of whatever instance is read: dense
        // where no array has a hole, sparse where every array was allocated sparse. Why only arrays
        // of scalars: an array of references keeps a dense storage class wherever it is held.
        if matches!(
            loaded.ty.payload,
            Some(PayloadKind::Array(
                ArrayElementKind::Scalar(_)
                    | ArrayElementKind::Int32Number
                    | ArrayElementKind::Int64BigInt
                    | ArrayElementKind::NullHoles(_)
                    | ArrayElementKind::SparseNullableScalar(_)
                    | ArrayElementKind::NullableScalar(_)
            ))
        ) {
            if self.facts.array_layout.dense_object_field(identity)
                || self.facts.array_layout.lean_field(identity)
            {
                loaded.array_density = ArrayDensity::Dense;
            } else if self.facts.array_layout.sparse_object_field(identity) {
                loaded.array_density = ArrayDensity::Sparse;
            }
        }
        Ok(loaded)
    }
    fn snapshot_receiver(&mut self, receiver: ObjectHandle) -> ObjectHandle {
        // The cells of a fixed object do not move with its handle, so a copy protects nothing.
        if self.fixed_object(receiver).is_some() {
            return receiver;
        }
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__receiver_{}", slot.0),
            ty: self.buffer.heap[receiver.slot.0].ty.clone(),
            initializer: None,
        });
        self.copy(receiver.slot, slot);
        // A suspension can expose a receiver change before its eventual use.
        if !self.slicing {
            self.slots.snapshot_slots.insert(slot);
        }
        ObjectHandle { slot, ..receiver }
    }

    fn handle_shape(&self, receiver: ObjectHandle) -> Option<ShapeId> {
        match receiver.layout {
            ObjectLayout::Ready(shape) => Some(shape),
            ObjectLayout::Initializing(constructor) => self.methods[&constructor].object_shape,
        }
    }
    pub(super) fn fixed_object(&self, receiver: ObjectHandle) -> Option<&FixedObject> {
        self.storage
            .fixed_objects
            .get(&self.handle_shape(receiver)?)
    }
    /// The fixed cell that stands for cell `index` of the receiver's array; the shape header has none.
    fn fixed_cell(&self, receiver: ObjectHandle, index: i32) -> Option<Option<SlotId>> {
        let fixed = self.fixed_object(receiver)?;
        let ordinal = usize::try_from(index - 1).ok().map(|cell| cell / 2);
        Some(ordinal.and_then(|ordinal| {
            let cell = fixed.cells[ordinal];
            if field_payload_offset(ordinal) == index {
                cell.payload
            } else {
                cell.tag
            }
        }))
    }

    fn object_set(&mut self, receiver: ObjectHandle, index: i32, value: SlotId) {
        if let Some(cell) = self.fixed_cell(receiver, index) {
            if let Some(cell) = cell {
                self.copy(value, cell);
            }
            return;
        }
        let index = self.int32_literal(index);
        self.push(receiver.slot);
        self.push(index.0);
        self.push(value);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
    }

    /// `object_get` of the payload of a field whose type is a reference that is always there.
    fn object_get_payload(&mut self, place: ObjectPlace, ty: ValueType, output: SlotId) {
        let index = field_payload_offset(place.ordinal);
        // Why only a finished object: a constructor, or a method it calls, can read a field it has
        // yet to assign, whatever the type of the field says. An unset field is read by no
        // statement before its first store, but a pass that moves the read could do so.
        if matches!(
            ty.payload,
            Some(PayloadKind::Array(_) | PayloadKind::Object(_))
        ) && !ty.nullable()
            && matches!(place.receiver.layout, ObjectLayout::Ready(shape)
                if !self.facts.unset_fields.contains(
                    &self.objects.shapes[&shape][place.ordinal].identity()))
        {
            self.object_get_present(place.receiver, index, output);
        } else {
            let before = self.buffer.code.len();
            self.object_get(place.receiver, index, output);
            // Why only a field the constructor has assigned on this path: the cell of another
            // holds no reference yet, and a copy of the read before the assignment sees that.
            if matches!(
                ty.payload,
                Some(PayloadKind::Array(_) | PayloadKind::Object(_))
            ) && !ty.nullable()
                && self.constructor_assigned(place)
            {
                self.mark_exact(place.receiver, before);
            }
        }
    }

    /// `object_get` of a cell that holds a reference that is there.
    fn object_get_present(&mut self, receiver: ObjectHandle, index: i32, output: SlotId) {
        if self.fixed_cell(receiver, index).is_some() {
            self.object_get(receiver, index, output);
            return;
        }
        let index = self.int32_literal(index);
        let before = self.buffer.code.len();
        self.abi_present_get(receiver.slot, index.0, output);
        self.mark_exact(receiver, before);
    }

    /// The read emitted since `before`, if it is a read of a cell array, as one whose representation is the
    /// same in every object that reaches it.
    fn mark_exact(&mut self, receiver: ObjectHandle, before: usize) {
        if self.exact_layout(receiver)
            && let [.., Instruction::Extern(signature, _)] = &mut self.buffer.code[before..]
            && typeudon_externs::entry(signature.as_str()).is_some_and(|row| {
                row.id == typeudon_externs::ExternId::array_get(typeudon_externs::Element::Object)
            })
        {
            *signature = std::mem::take(signature).proven_exact();
        }
    }

    /// Whether every object that reaches a read through `receiver` has the layout of its shape.
    /// Why not for a member of a view: a value of a union is narrowed to the member by a test, and
    /// a copy of the read moved before the test meets another member, whose cell at the same
    /// offset holds another representation.
    fn exact_layout(&self, receiver: ObjectHandle) -> bool {
        self.handle_shape(receiver).is_some_and(|shape| {
            !self.objects.valued.contains_key(&shape)
                && !self.objects.views.values().any(|view| {
                    view.implementations
                        .contains_key(&self.objects.copied_class(shape))
                })
        })
    }

    fn object_get(&mut self, receiver: ObjectHandle, index: i32, output: SlotId) {
        if let Some(cell) = self.fixed_cell(receiver, index) {
            if let Some(cell) = cell {
                self.copy(cell, output);
            }
            return;
        }
        self.raw_object_get(receiver.slot, index, output);
    }

    fn raw_object_get(&mut self, receiver: SlotId, index: i32, output: SlotId) {
        let index = self.int32_literal(index);
        // Why not `abi_descriptor_get`: the receiver's shape is only known where the read runs,
        // after an `instanceof` test, and a hoisted copy of the read can meet a shorter object.
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[receiver, index.0],
            output,
        );
    }

    /// The length cell of the field `place` names, when it keeps one.
    fn typed_array_length_cell(&self, place: ObjectPlace) -> Option<(SlotId, SlotId)> {
        let object = self.fixed_object(place.receiver)?;
        Some((
            object.lengths[place.ordinal]?,
            object.int32_lengths[place.ordinal]?,
        ))
    }
    fn store_typed_array_length(&mut self, place: ObjectPlace, value: Value) {
        let (Some((length, int32_length)), Some(array)) =
            (self.typed_array_length_cell(place), value.payload)
        else {
            return;
        };
        let Some(PayloadKind::TypedArray(kind)) = value.ty.payload else {
            return;
        };
        let end = self.label();
        self.branch_if_absent(value, end);
        let count = self.int32_temporary();
        self.abi_extern(&typed_array::length_signature(kind), &[array], count.0);
        let number = self.int32_number(count);
        self.copy(number.slot, length);
        self.copy(count.0, int32_length);
        self.mark(&end);
    }

    // Descriptor tags extend the ordinary value tags (0, 1, 2) with a fourth
    // state: no own property. A read must still return JS undefined, never
    // expose that fourth tag as a JavaScript value.
    const ABSENT_PROPERTY: u8 = 3;

    pub(super) fn object_property_presence(&mut self, place: ObjectPlace) -> ScalarValue {
        let tag = self.tag_literal(2);
        self.object_get(place.receiver, field_tag_offset(place.ordinal), tag);
        let absent = self.tag_literal(Self::ABSENT_PROPERTY);
        let equal = self.tags_equal(tag, absent);
        let result = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::BooleanUnaryNegation.signature(),
            &[equal.slot],
            result.slot,
        );
        result
    }

    // Only generated after an ordinary value store: a false flag replaces
    // that store's undefined tag with the absence tag. A true flag leaves
    // the value's own tag intact (including explicitly written undefined).
    pub(super) fn store_object_property_presence(
        &mut self,
        place: ObjectPlace,
        flag: Value,
    ) -> Result<()> {
        let flag = presence_flag(place, flag)?;
        let absent = self.label();
        let end = self.label();
        self.push(flag.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        self.store_absent_tag(place);
        self.mark(&end);
        Ok(())
    }

    fn store_absent_tag(&mut self, place: ObjectPlace) {
        let tag = self.tag_literal(Self::ABSENT_PROPERTY);
        self.object_set(place.receiver, field_tag_offset(place.ordinal), tag);
    }

    /// Whether the constructor that `place` is the receiver of has assigned the field on every
    /// path to here.
    fn constructor_assigned(&self, place: ObjectPlace) -> bool {
        match (place.receiver.layout, self.storage.readiness.as_ref()) {
            (ObjectLayout::Initializing(constructor), Some(readiness)) => {
                readiness.constructor == constructor
                    && readiness.live
                    && readiness.initialized.contains(&place.ordinal)
            }
            _ => false,
        }
    }

    pub(super) fn load_object_field(&mut self, place: ObjectPlace) -> Value {
        self.mode.loaded_typed_array_length = None;
        let ty = match (place.receiver.layout, self.storage.readiness.as_ref()) {
            (ObjectLayout::Initializing(constructor), Some(readiness))
                if readiness.constructor == constructor
                    && readiness.live
                    && readiness.initialized.contains(&place.ordinal) =>
            {
                // Reuse the same path-sensitive evidence required at normal
                // constructor exit, including absence allowed by the declared type.
                readiness.required[place.ordinal]
            }
            _ => place.ty,
        };
        let value = self.allocate(ty);
        if let Some(tag) = value.tag {
            self.object_get(place.receiver, field_tag_offset(place.ordinal), tag);
            if self
                .field_key(place)
                .is_some_and(|key| self.objects.optional_fields.contains(&key))
            {
                let absent = self.tag_literal(Self::ABSENT_PROPERTY);
                let is_absent = self.tags_equal(tag, absent);
                let end = self.label();
                self.push(is_absent.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(end));
                let undefined = self.tag_literal(2);
                self.copy(undefined, tag);
                self.mark(&end);
            }
        }
        if let Some(payload) = value.payload {
            if nullable::canonical_native_reference(value.ty) {
                self.object_get_payload(place, value.ty, payload);
                self.mode.loaded_typed_array_length = self
                    .typed_array_length_cell(place)
                    .map(|length| (payload, length));
                return value;
            }
            let end = self.label();
            self.branch_if_absent(value, end);
            if self.int32_field(place) || self.bit_field(place) {
                let cell = self.int32_temporary();
                self.object_get(place.receiver, field_payload_offset(place.ordinal), cell.0);
                // A suspension can expose a change of the field before the copy is read.
                if !self.slicing {
                    self.slots.snapshot_slots.insert(cell.0);
                }
                self.abi_extern(KnownExtern::IntToDouble.signature(), &[cell.0], payload);
                self.proof.safe_integer_numbers.insert(payload);
                // A view of an absent read would name a cell nothing wrote.
                if !value.ty.undefined {
                    self.slots.views.record_int32(payload, cell.0);
                }
            } else if self.int64_field(place) {
                let cell = self.temporary(ScalarKind::UdonLong);
                self.object_get(
                    place.receiver,
                    field_payload_offset(place.ordinal),
                    cell.slot,
                );
                let text = self
                    .scalar_to_text(cell)
                    .expect("an Int64 has decimal text");
                self.copy(text.slot, payload);
            } else {
                self.object_get_payload(place, value.ty, payload);
                if let Some(cell) = self
                    .fixed_object(place.receiver)
                    .and_then(|fixed| fixed.cells[place.ordinal].payload)
                {
                    self.alias_descriptor_shadow(cell, payload);
                }
            }
            self.mark(&end);
        }
        self.judge_destroyed(value);
        value
    }

    /// The shape and field the object field `place` names.
    fn field_key(&self, place: ObjectPlace) -> Option<(ShapeId, FieldId)> {
        match place.receiver.layout {
            ObjectLayout::Ready(shape) => self.objects.shapes[&shape]
                .get(place.ordinal)
                .map(|field| (shape, field.identity())),
            ObjectLayout::Initializing(constructor) => {
                let method = &self.methods[&constructor];
                method.object_shape.zip(
                    method
                        .object_fields
                        .as_ref()
                        .and_then(|fields| fields.get(place.ordinal))
                        .map(|field| field.identity),
                )
            }
        }
    }

    /// Whether the field `place` names keeps its payload as a boxed Int32 (`Carrier::Int32`).
    pub(super) fn int32_field(&self, place: ObjectPlace) -> bool {
        self.field_carrier(place) == Carrier::Int32
    }

    /// Whether the field `place` names keeps the bit pattern of its payload in a boxed Int32
    /// (`Carrier::Int32Bits`).
    pub(super) fn bit_field(&self, place: ObjectPlace) -> bool {
        self.field_carrier(place) == Carrier::Int32Bits
    }

    /// The cell the numeric storage selection chose for the Number field `place` names.
    fn field_carrier(&self, place: ObjectPlace) -> Carrier {
        if !self.optimize_number_inputs
            || place.ty.payload != Some(PayloadKind::Scalar(ScalarKind::Number))
            || place.ty.null
        {
            return Carrier::Double;
        }
        self.field_key(place)
            .map_or(Carrier::Double, |(shape, field)| {
                self.field_cell(self.facts, shape, field)
            })
    }

    /// Whether the field `place` names keeps its payload as a boxed Int64 (`Storage::int64_field`),
    /// the decimal text being built where a string is read.
    pub(super) fn int64_field(&self, place: ObjectPlace) -> bool {
        if !self.optimize_number_inputs
            || place.ty.payload != Some(PayloadKind::Scalar(ScalarKind::BigInt))
            || place.ty.null
        {
            return false;
        }
        self.field_key(place)
            .is_some_and(|key| self.facts.storage.int64_field(key.0, key.1))
    }

    /// The Int64 payload of an `int64_field` of a constructed object, without its decimal text.
    pub(super) fn load_object_int64(&mut self, place: ObjectPlace) -> Result<ScalarValue> {
        anyhow::ensure!(
            matches!(place.receiver.layout, ObjectLayout::Ready(_)) && self.int64_field(place),
            "an Int64 field is read as a cell only on a constructed object"
        );
        let cell = self.temporary(ScalarKind::UdonLong);
        self.object_get(
            place.receiver,
            field_payload_offset(place.ordinal),
            cell.slot,
        );
        Ok(cell)
    }

    /// Stores an Int64 into an `int64_field` of a constructed object. Why no tag: a field that
    /// cannot be absent is never read with one.
    pub(super) fn store_object_int64(
        &mut self,
        place: ObjectPlace,
        cell: ScalarValue,
    ) -> Result<()> {
        anyhow::ensure!(
            matches!(place.receiver.layout, ObjectLayout::Ready(_))
                && self.int64_field(place)
                && place.mutable
                && !place.ty.nullable(),
            "an Int64 field is written as a cell only on a constructed object"
        );
        self.object_set(
            place.receiver,
            field_payload_offset(place.ordinal),
            cell.slot,
        );
        Ok(())
    }

    pub(super) fn store_object_field(&mut self, place: ObjectPlace, value: Value) -> Result<()> {
        if value.ty.undefined
            && let Some(key) = self
                .field_key(place)
                .filter(|key| self.objects.optional_fields.contains(key))
        {
            self.facts.present_undefined.store(key, place.holder);
        }
        self.write_object_field(place, value, Presence::Present)
    }
    /// Why a store apart from `store_object_field`: a record literal knows which of its optional
    /// properties are left absent, and records only those it may leave present with `undefined`.
    /// Why `presence` is taken here: a literal's absent property gets its tag in one store, not
    /// the value's tag followed by a second store over it.
    fn write_object_field(
        &mut self,
        place: ObjectPlace,
        value: Value,
        presence: Presence,
    ) -> Result<()> {
        self.require_erased_array_density(value)?;
        let plan = store_fit::adapt(
            self.program,
            store_fit::StoreBoundary::ObjectField,
            value.ty,
            place.ty,
            Some(store_fit::ScalarStorage::Slot(place.ty)),
        )
        .map_err(store_fit::adaptation_error)?;
        let value = if plan.opaque {
            self.adapt_opaque(value, place.ty)?
        } else {
            value
        };
        let value = if plan.mixed {
            self.adapt_mixed(value, place.ty)?
        } else {
            value
        };
        let value = self.widen_runtime_stored(value, store_fit::ScalarStorage::Slot(place.ty))?;
        // An assignment may capture its place before its RHS publishes this.
        // Recheck the publication restriction at the actual store as well: whether the receiver
        // is published is known only at this visit.
        if let ObjectLayout::Initializing(constructor) = place.receiver.layout
            && self
                .storage
                .readiness
                .as_ref()
                .is_some_and(|state| state.constructor == constructor && state.published)
        {
            let shape = self
                .objects
                .constructors
                .iter()
                .find_map(|(shape, owner)| (*owner == constructor).then_some(*shape))
                .expect("Ready constructor shape");
            let (ty, mutable) = self.objects.shapes[&shape][place.ordinal].writable_value()?;
            if !mutable {
                return Err(
                    ConstructionRefusal::ReadonlyFieldCannotBeWrittenAfterConstructorPublication
                        .error(),
                );
            }
            if !ty.accepts(value.ty) && super::nullable::object_layouts_differ(value.ty, ty) {
                return Err(crate::refusals::width_subtyping(
                    crate::refusals::RuleId::WidthSubtyping,
                    value.ty,
                    ty,
                ));
            }
            ensure!(
                ty.accepts(value.ty),
                "published constructor field requires its Ready value type"
            );
        }
        // A value whose payload fits and that may only be absent where the field's type says it is
        // not (an element read the compiler cannot prove present) is a program the author can fix,
        // so it is a rejection, as for a local, and not an internal failure.
        if let Some(failure) = store_fit::object_field_failure(value.ty, place.ty) {
            match failure {
                store_fit::ObjectFailure::Undefined => {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::AValueThatMayBeUndefinedSuch,
                        format_args!(
                            "a value that may be undefined, such as an array element the compiler cannot prove in bounds, is stored where the declared type excludes undefined; copy it into a local and test the local (`const v = a[i]; if (v !== undefined) ...`), or declare it as `T | undefined`"
                        ),
                    ));
                }
                store_fit::ObjectFailure::WidthSubtyping => {
                    return Err(crate::refusals::width_subtyping(
                        crate::refusals::RuleId::WidthSubtyping,
                        value.ty,
                        place.ty,
                    ));
                }
                store_fit::ObjectFailure::DoesNotFit => {
                    if !place.ty.accepts(value.ty) {
                        return Err(store_fit::StoreMismatch::ObjectField.error());
                    }
                }
            }
        }
        if let ObjectLayout::Initializing(constructor) = place.receiver.layout
            && let Some(readiness) = &mut self.storage.readiness
            && readiness.constructor == constructor
            && readiness.live
        {
            let index = place.ordinal;
            if readiness.required[index].accepts(value.ty) {
                readiness.initialized.insert(index);
            } else {
                // The flow leaves a field unassigned after a placeholder its type excludes.
                // Why not an authored rule: the store fit above already refused every other type
                // the joined field admits, so only the undefined placeholder can reach here.
                ensure!(
                    value.ty == ValueType::UNDEFINED,
                    "a constructor stores a value that the field's initialized type excludes"
                );
                readiness.initialized.remove(&index);
            }
        }
        if nullable::canonical_native_reference(place.ty) {
            let payload = if value.ty.payload.is_none() {
                self.allocate(place.ty.present()).slot()
            } else {
                value.slot()
            };
            self.object_set(place.receiver, field_payload_offset(place.ordinal), payload);
        } else if let Some(payload) = value.payload {
            let end = self.label();
            self.branch_if_absent(value, end);
            let payload = if self.bit_field(place) {
                // Only bitwise operators read the field, and they take ToInt32 of what they read.
                self.coerce_int32(ScalarValue {
                    slot: payload,
                    kind: ScalarKind::Number,
                })?
                .0
            } else if self.int32_field(place) {
                // The analysis showed every store an integer in range that is never `-0`.
                self.bounded_int32(ScalarValue {
                    slot: payload,
                    kind: ScalarKind::Number,
                })
                .0
            } else if self.int64_field(place) {
                // The analysis showed every store a safe integer, so the parse cannot fail.
                let cell = self.temporary(ScalarKind::UdonLong);
                self.abi_extern(KnownExtern::Int64Parse.signature(), &[payload], cell.slot);
                cell.slot
            } else {
                payload
            };
            self.object_set(place.receiver, field_payload_offset(place.ordinal), payload);
            if let Some(owner) = self
                .fixed_object(place.receiver)
                .and_then(|fixed| fixed.cells[place.ordinal].payload)
            {
                self.refresh_descriptor_shadow(owner);
            }
            self.mark(&end);
        }
        self.store_typed_array_length(place, value);
        // Why no tag for a field whose type is never absent: a tag is read only where the read's
        // type has one, which on a constructed object is the field's own, and by the presence query
        // (`object_property_presence`), which only optional fields are asked. Why only a
        // constructor that reads nothing of its object: inside it a field not yet assigned is read
        // with a tag. Why not a record other behaviours are handed: their code is not this
        // program's.
        let unread_here = match place.receiver.layout {
            ObjectLayout::Ready(_) => true,
            ObjectLayout::Initializing(constructor) => {
                analysis::constructor_effects::only_stores(&self.program.functions, constructor)
            }
        };
        let never_read = unread_here
            && !value.ty.undefined
            && !value.ty.null
            && self.handle_shape(place.receiver).is_some_and(|shape| {
                self.objects
                    .shapes
                    .get(&shape)
                    .and_then(|fields| fields.get(place.ordinal))
                    .and_then(|field| field.writable_value().ok())
                    .is_some_and(|(ty, _)| !ty.tagged())
            });
        let skip_tag = never_read || place.tag_stored && !place.ty.nullable();
        match presence {
            Presence::Present if skip_tag => {}
            Presence::Present => self.store_value_tag(place, value),
            Presence::Absent => self.store_absent_tag(place),
            Presence::When(flag) => {
                let absent = self.label();
                let end = self.label();
                self.push(flag.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(absent));
                self.store_value_tag(place, value);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&absent);
                self.store_absent_tag(place);
                self.mark(&end);
            }
        }
        Ok(())
    }

    fn store_value_tag(&mut self, place: ObjectPlace, value: Value) {
        let tag = self.tag(value);
        self.object_set(place.receiver, field_tag_offset(place.ordinal), tag);
    }
}

/// Whether the property a field store makes is there at all.
#[derive(Clone, Copy)]
enum Presence {
    Present,
    /// A literal that leaves an optional property out.
    Absent,
    /// The property is there when the Boolean is true.
    When(ScalarValue),
}

fn presence_flag(place: ObjectPlace, flag: Value) -> Result<ScalarValue> {
    let flag = flag.plain()?;
    anyhow::ensure!(
        flag.kind == ScalarKind::Boolean && place.ty.undefined,
        "property presence requires an optional object field"
    );
    Ok(flag)
}

/// How a record literal's optional property gets its presence flag, for `PresentUndefined`.
struct PresenceOrigin {
    /// The flag is not a constant absence, so the property may be present with `undefined`.
    written: bool,
    /// Source properties whose presence and value a spread copied into this one.
    copied: Vec<Slot>,
}
