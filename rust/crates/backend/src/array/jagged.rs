use super::*;
use typeudon_externs::KnownExtern;

/// The element kinds a jagged array's innermost arrays may hold, with the fixed Udon array each
/// is copied to.
fn leaf_kind(kind: ScalarKind) -> Result<NativeArrayKind> {
    Ok(match kind {
        ScalarKind::Number => NativeArrayKind::Number,
        ScalarKind::Boolean => NativeArrayKind::Boolean,
        ScalarKind::String => NativeArrayKind::String,
        ScalarKind::BigInt => NativeArrayKind::BigInt,
        ScalarKind::UdonInt => NativeArrayKind::Int32,
        _ => {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AnArrayOfArraysOfThisElement,
                format_args!(
                    "an array of arrays of this element type has no fixed Udon array to travel in"
                ),
            ));
        }
    })
}

fn boxed_array() -> ValueType {
    ValueType::native(NativeKind::External(ExternalType(&BOXED_ARRAY)))
}

impl Emitter<'_> {
    /// The `SystemObjectArray` that carries an array of arrays: the positions of each inner array
    /// (`presence` false) or the flags that say which of them hold an element (`presence` true).
    pub(crate) fn jagged_to_wire(&mut self, source: Value, presence: bool) -> Result<Value> {
        let array = ArrayDescriptor::from_value(source)?;
        let inner = match array.element {
            ArrayElementKind::Scalar(scalar) => {
                let kind = leaf_kind(scalar)?;
                return if presence {
                    self.copy_array_presence_to_native(source)
                } else {
                    self.copy_array_positions_to_native(source, kind)
                };
            }
            ArrayElementKind::Array(nested) => nested.element(),
            _ => bail!("jagged array copy requires an array of arrays"),
        };
        // Why not carried: the callee's array of arrays is dense, so a hole made by
        // `new Array<T[]>(length)` would read as `null` there and as `undefined` in JavaScript.
        if !(source.density() != ArrayDensity::Sparse) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AnArrayOfArraysMadeByNew,
                format_args!(
                    "an array of arrays made by `new Array<T[]>(length)` or written past its end has holes and cannot be passed to another behaviour; build it with `push` or an array literal"
                ),
            ));
        };
        let length = self.array_logical_length(array);
        let wire = self.allocate(boxed_array());
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            wire.slot(),
        );
        self.each_index(length, |this, index| {
            let row = this.read_array_element(ArrayElement {
                array,
                index,
                proven_present: true,
                inside: true,
                appends: false,
            })?;
            debug_assert_eq!(row.ty, ValueType::array(inner));
            let copy = this.jagged_to_wire(row, presence)?;
            this.abi_void(
                KnownExtern::ObjectSet.signature(),
                &[wire.slot(), index.0, copy.slot()],
            );
            Ok(())
        })?;
        Ok(wire)
    }

    /// The array of arrays that `jagged_to_wire` copied. `element` is the element kind of the
    /// result: its own copy of every inner array, and holes where `presence` says.
    pub(crate) fn jagged_from_wire(
        &mut self,
        positions: Value,
        presence: Value,
        element: ArrayElementKind,
    ) -> Result<Value> {
        let nested = match element {
            ArrayElementKind::Scalar(scalar) => {
                let kind = leaf_kind(scalar)?;
                return self.copy_native_arrays_to_array(positions, presence, kind);
            }
            ArrayElementKind::Array(nested) => nested,
            _ => bail!("jagged array conversion requires an array of arrays"),
        };
        let mut result = self.allocate(ValueType::array(element));
        // Why dense: the storage class of an array of references is checked to be dense.
        result.array_density = ArrayDensity::Dense;
        let descriptor = ArrayDescriptor::from_value(result)?;
        let length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::ObjectLength.signature(),
            &[positions.slot()],
            length.0,
        );
        self.initialize_array(descriptor, length);
        let inner = nested.element();
        let (positions_type, presence_type) = match inner {
            ArrayElementKind::Array(_) => (boxed_array(), boxed_array()),
            ArrayElementKind::Scalar(scalar) => (
                ValueType::native_array(leaf_kind(scalar)?),
                ValueType::native_array(NativeArrayKind::Boolean),
            ),
            _ => bail!("jagged array conversion requires an array of arrays"),
        };
        let inner_positions = self.allocate(positions_type);
        let inner_presence = self.allocate(presence_type);
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[presence.slot(), null],
            absent.slot,
        );
        self.each_index(length, |this, index| {
            this.abi_extern(
                KnownExtern::ObjectGet.signature(),
                &[positions.slot(), index.0],
                inner_positions.slot(),
            );
            // A caller that wrote the positions alone (UdonSharp) leaves the presence variable
            // null, and every position holds an element.
            let none = this.label();
            let end = this.label();
            this.push(absent.slot);
            this.buffer.code.push(Instruction::JumpIfFalse(none));
            this.copy(null, inner_presence.slot());
            this.buffer.code.push(Instruction::Jump(end));
            this.mark(&none);
            this.abi_extern(
                KnownExtern::ObjectGet.signature(),
                &[presence.slot(), index.0],
                inner_presence.slot(),
            );
            this.mark(&end);
            let row = this.jagged_from_wire(inner_positions, inner_presence, inner)?;
            this.store_array_element(
                ArrayElement {
                    array: descriptor,
                    index,
                    proven_present: false,
                    inside: false,
                    appends: false,
                },
                row,
            )
        })?;
        Ok(result)
    }

    /// Runs `body` once for each index below `length`.
    pub(super) fn each_index(
        &mut self,
        length: integer::Int32Value,
        mut body: impl FnMut(&mut Self, integer::Int32Value) -> Result<()>,
    ) -> Result<()> {
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.0);
        let head = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        body(self, index)?;
        // The index was below an Int32 length, so one more stays in range.
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(())
    }
}
