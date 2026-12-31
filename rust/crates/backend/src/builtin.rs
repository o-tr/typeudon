//! JavaScript builtins have dedicated opaque representations. Error is neither
//! a project record nor a CLR exception; its cells store the observed message and language error name.
use super::*;
use typeudon_externs::KnownExtern;
use typeudon_externs::{Element, Scalar};

/// The cell of an Error packet that holds the tag of the project class that built it.
const CLASS_CELL: i32 = 5;

/// The room an Error cell has for the parameter properties of a project subclass.
const MAX_FIELDS: usize = 32;

impl Emitter<'_> {
    pub(super) fn builtin_construct(
        &mut self,
        kind: BuiltinKind,
        name: ErrorName,
        arguments: &[Value],
    ) -> Result<Value> {
        match kind {
            BuiltinKind::Error => {
                // The frontend gives a project Error subclass a class tag and, when its constructor assigns
                // one, a name after the message.
                ensure!(
                    arguments.len() <= 3 + 2 * MAX_FIELDS
                        && (arguments.len() <= 3 || arguments.len() % 2 == 1),
                    "Error accepts at most one message"
                );
                let empty = self.literal(ScalarKind::String, String::new());
                let mut message = self.temporary(ScalarKind::String);
                self.copy(empty.slot, message.slot);
                if let Some(value) = arguments.first().copied() {
                    receivers::ErrorOperand::require_message(value.ty)?;
                    if value.ty.payload.is_some() {
                        if value.ty.undefined {
                            // The payload is not read when the supplied message
                            // is undefined; Error(undefined).message is empty.
                            let end = self.label();
                            let present = self.is_present(value);
                            self.push(present.slot);
                            self.buffer.code.push(Instruction::JumpIfFalse(end));
                            self.copy(value.slot(), message.slot);
                            self.mark(&end);
                        } else {
                            message = value.plain()?;
                        }
                    }
                }
                // After the message come the class tag and the name, then each parameter property
                // as the number of its cell and its value.
                let fields = if arguments.len() > 3 { MAX_FIELDS } else { 0 };
                let error = self.language_error_with_fields(name.text(), message, fields);
                let mut cells: Vec<(SlotId, SlotId)> = Vec::new();
                if let [_, tag, class_name, rest @ ..] = arguments {
                    let tag_cell = self.int32_literal(CLASS_CELL).0;
                    let name_cell = self.int32_literal(1).0;
                    cells.push((tag_cell, tag.slot()));
                    cells.push((name_cell, class_name.slot()));
                    cells.extend(rest.chunks(2).map(|pair| (pair[0].slot(), pair[1].slot())));
                }
                for (index, value) in cells {
                    self.push(error.slot());
                    self.push(index);
                    self.push(value);
                    self.buffer.code.push(Instruction::Extern(
                        KnownExtern::ObjectSet.signature().into(),
                        3,
                    ));
                }
                Ok(error)
            }
            BuiltinKind::ReasonPacket => bail!("an internal reason packet is not constructible"),
            BuiltinKind::Promise => {
                anyhow::bail!("a Promise is not built by new")
            }
        }
    }

    pub(super) fn builtin_member(
        &mut self,
        member: BuiltinMember,
        receiver: Value,
    ) -> Result<Value> {
        receivers::ErrorReceiver::require(receiver.ty)?;
        Ok(self.error_member_slot(member, receiver.slot()).into())
    }

    /// The cell of an Error packet that holds a member, the CLR type its boxed value has and
    /// the scalar it reads as.
    pub(super) fn error_cell(member: BuiltinMember) -> (i32, Element, ScalarKind) {
        match member {
            BuiltinMember::ErrorMessage => (0, Element::String, ScalarKind::String),
            BuiltinMember::LiftedErrorMember(_) => {
                unreachable!("post-lowering checks lifted Error reads")
            }
            BuiltinMember::ErrorName => (1, Element::String, ScalarKind::String),
            BuiltinMember::ErrorClass => (
                CLASS_CELL,
                Element::Scalar(Scalar::Double),
                ScalarKind::Number,
            ),
            BuiltinMember::ErrorEncoding => (2, Element::Scalar(Scalar::Int32), ScalarKind::Number),
            BuiltinMember::ErrorArgument => {
                (3, Element::Scalar(Scalar::Double), ScalarKind::Number)
            }
            BuiltinMember::ErrorReason => (4, Element::Scalar(Scalar::Int32), ScalarKind::Number),
            BuiltinMember::ErrorField(ERROR_NAME_FIELD, scalar) => (1, Element::String, scalar),
            BuiltinMember::ErrorField(ERROR_MESSAGE_FIELD, scalar) => (0, Element::String, scalar),
            BuiltinMember::ErrorField(field, scalar) => {
                let kind = match scalar {
                    ScalarKind::Number => Element::Scalar(Scalar::Double),
                    ScalarKind::Boolean => Element::Scalar(Scalar::Boolean),
                    _ => Element::String,
                };
                (ERROR_FIELD_CELL_BASE + i32::from(field), kind, scalar)
            }
        }
    }

    pub(super) fn error_member_slot(
        &mut self,
        member: BuiltinMember,
        receiver: SlotId,
    ) -> ScalarValue {
        let (index, kind, scalar) = Self::error_cell(member);
        if kind == Element::Scalar(Scalar::Int32) && scalar == ScalarKind::Number {
            // The structured cells are boxed Int32 and a Number slot is a Double.
            let cell = self.int32_temporary().0;
            self.error_packet_scalar(receiver, index, kind, cell);
            return self.int32_temporary_number(integer::Int32Value(cell));
        }
        let output = self.temporary(scalar);
        self.error_packet_scalar(receiver, index, kind, output.slot);
        output
    }

    /// Writes a parameter property of an Error subclass into its cell. The packet is shared by
    /// every reference to the Error, so the write is seen through them all, as in JavaScript.
    pub(super) fn store_error_field(
        &mut self,
        packet: SlotId,
        member: BuiltinMember,
        value: Value,
    ) -> Result<()> {
        let (index, _, scalar) = Self::error_cell(member);
        let value = value.plain()?;
        receivers::ErrorOperand::require_field_kind(scalar, value.kind)?;
        let index = self.int32_literal(index);
        self.push(packet);
        self.push(index.0);
        self.push(value.slot);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
        Ok(())
    }

    pub(super) fn error_packet_object(&mut self, packet: SlotId, index: i32) -> SlotId {
        let output = self.boxed_slot();
        let index = self.int32_literal(index);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[packet, index.0],
            output,
        );
        output
    }

    pub(super) fn error_packet_scalar(
        &mut self,
        packet: SlotId,
        index: i32,
        kind: Element,
        output: SlotId,
    ) {
        // Packet construction fixes each cell's boxed type. Get cannot write a
        // typed scalar slot: its result keeps its own type (checked through public APIs).
        let boxed = self.error_packet_object(packet, index);
        self.abi_extern(&ids::unbox(kind.name()), &[boxed], output);
    }
}

impl Emitter<'_> {
    pub(super) fn raise_range_error(&mut self, message: &str) -> Result<()> {
        let message = self.literal(ScalarKind::String, message.into());
        let error = self.language_error("RangeError", message);
        self.capture_exception(error)?;
        self.raise()
    }
    pub(super) fn language_error(&mut self, name: &str, message: ScalarValue) -> Value {
        self.language_error_with_fields(name, message, 0)
    }

    /// An Error cell with room for the parameter properties of a project subclass.
    fn language_error_with_fields(
        &mut self,
        name: &str,
        message: ScalarValue,
        fields: usize,
    ) -> Value {
        let result = self.allocate(ValueType::builtin(BuiltinKind::Error));
        let slot = result.slot();
        self.slots.error_object_temps.insert(slot);
        let length =
            self.int32_literal(CLASS_CELL + 1 + i32::try_from(fields).expect("few fields"));
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[length.0], slot);
        let name_text = name;
        let name = self.literal(ScalarKind::String, name.into());
        for (index, value) in [(0, message.slot), (1, name.slot)] {
            let index = self.int32_literal(index);
            self.push(slot);
            self.push(index.0);
            self.push(value);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
        }
        let encoding = self.int32_literal(0);
        let argument = self.number_literal(0.0);
        let tag = [ErrorName::RangeError, ErrorName::TypeError]
            .into_iter()
            .find(|class| class.text() == name_text)
            .map_or(0, ErrorName::tag);
        let tag = self.number_literal(f64::from(tag));
        for (index, value) in [
            (2, encoding.0),
            (3, argument.slot),
            (4, encoding.0),
            (CLASS_CELL, tag.slot),
        ] {
            let index = self.int32_literal(index);
            self.push(slot);
            self.push(index.0);
            self.push(value);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
        }
        result
    }
    pub(super) fn allocation_error(&mut self, input: ScalarValue, reason: i32) -> Value {
        let empty = self.literal(ScalarKind::String, String::new());
        let error = self.language_error("RangeError", empty);
        let encoding = self.int32_literal(1);
        let reason = self.int32_literal(reason);
        for (index, value) in [(2, encoding.0), (3, input.slot), (4, reason.0)] {
            let index = self.int32_literal(index);
            self.push(error.slot());
            self.push(index.0);
            self.push(value);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
        }
        error
    }
}
