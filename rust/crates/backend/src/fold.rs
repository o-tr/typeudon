use super::*;
use crate::fold_bindings;
use typeudon_fold_core::{UStr, Value as VmValue};

/// A compile-time constant of a type the fold bindings evaluate: the scalars and String.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Const {
    I32(i32),
    Bool(bool),
    I64(i64),
    U32(u32),
    U64(u64),
    U8(u8),
    F64(f64),
    F32(f32),
    String(Arc<[u16]>),
}

impl Const {
    fn to_vm(&self) -> VmValue {
        match self {
            Const::I32(v) => VmValue::I32(*v),
            Const::Bool(v) => VmValue::Bool(*v),
            Const::I64(v) => VmValue::I64(*v),
            Const::U32(v) => VmValue::U32(*v),
            Const::U64(v) => VmValue::U64(*v),
            Const::U8(v) => VmValue::U8(*v),
            Const::F64(v) => VmValue::F64(*v),
            Const::F32(v) => VmValue::F32(*v),
            Const::String(units) => VmValue::String(UStr::from(&units[..])),
        }
    }

    fn from_vm(value: VmValue) -> Option<Const> {
        Some(match value {
            VmValue::I32(v) => Const::I32(v),
            VmValue::Bool(v) => Const::Bool(v),
            VmValue::I64(v) => Const::I64(v),
            VmValue::U32(v) => Const::U32(v),
            VmValue::U64(v) => Const::U64(v),
            VmValue::U8(v) => Const::U8(v),
            VmValue::F64(v) => Const::F64(v),
            VmValue::F32(v) => Const::F32(v),
            VmValue::String(text) => Const::String(text.shared_units()),
            _ => return None,
        })
    }
}

// Compile-time evaluation of externs. Every scalar extern the emitter produces
// reaches `fold_extern` through `extern_value` or `abi_extern`; the inputs are
// known only through the constant tables the emitter already keeps for proofs.
impl Emitter<'_> {
    /// The constant a heap slot is proved to hold, by the slot's declared type.
    pub(super) fn slot_constant(&self, slot: SlotId) -> Option<Const> {
        match self.buffer.heap[slot.0].ty {
            SlotType::INT32 => match self.proof.values.get(&slot) {
                Some(proof::Fact::Int32(number)) => Some(Const::I32(*number)),
                _ => None,
            },
            SlotType::BOOLEAN => match self.proof.values.get(&slot) {
                Some(proof::Fact::Boolean(flag)) => Some(Const::Bool(*flag)),
                _ => None,
            },
            SlotType::DOUBLE => self
                .proof
                .known_numbers
                .get(&slot)
                .map(|bits| f64::from_bits(*bits))
                .filter(|number| !number.is_nan())
                .map(Const::F64),
            SlotType::SINGLE => self
                .slots
                .known_singles
                .get(&slot)
                .map(|bits| f32::from_bits(*bits))
                .filter(|number| !number.is_nan())
                .map(Const::F32),
            SlotType::INT64 | SlotType::UINT32 | SlotType::UINT64 | SlotType::BYTE => {
                self.slots.known_wide.get(&slot).cloned()
            }
            SlotType::STRING => self
                .slots
                .known_strings
                .get(&slot)
                .map(|text| Const::String(text.clone())),
            _ => None,
        }
    }

    /// A private typed enum cell, not a JavaScript Number or an Object[] frame value.
    pub(super) fn enum_cell(&mut self, udon_type: &str, initial: Option<i32>) -> SlotId {
        let cell = self.heap_cell("enum", udon_type);
        self.buffer.heap[cell.0].initializer = initial.map(|value| value.to_string());
        self.slots.stack_scratch.insert(cell);
        cell
    }

    /// A by-value enum argument holding a checked constant; getter cells are separate scratch.
    pub(super) fn enum_literal(&mut self, udon_type: &str, value: i32) -> SlotId {
        self.enum_cell(udon_type, Some(value))
    }

    /// Remembers that `slot` holds `constant`, in the table later folds read.
    fn record_constant(&mut self, slot: SlotId, constant: &Const) {
        match constant {
            Const::I32(number) => {
                self.proof.values.insert(slot, proof::Fact::Int32(*number));
            }
            Const::Bool(flag) => {
                self.proof.values.insert(slot, proof::Fact::Boolean(*flag));
            }
            Const::F64(number) => {
                self.proof.known_numbers.insert(slot, number.to_bits());
            }
            Const::F32(number) => {
                self.slots.known_singles.insert(slot, number.to_bits());
            }
            Const::String(text) => {
                self.slots.known_strings.insert(slot, text.clone());
            }
            Const::I64(_) | Const::U32(_) | Const::U64(_) | Const::U8(_) => {
                self.slots.known_wide.insert(slot, constant.clone());
            }
        }
    }

    /// An integer heap constant of a width other than Int32, remembered so later operations can
    /// fold it.
    pub(super) fn wide_literal(&mut self, kind: ScalarKind, constant: Const) -> ScalarValue {
        let text = match &constant {
            Const::I64(number) => number.to_string(),
            Const::U32(number) => number.to_string(),
            Const::U64(number) => number.to_string(),
            Const::U8(number) => number.to_string(),
            _ => unreachable!("a wide literal is an Int64, UInt32, UInt64 or Byte"),
        };
        let literal = self.literal(kind, text);
        self.record_constant(literal.slot, &constant);
        literal
    }

    /// A Single heap constant, remembered so later operations can fold it.
    pub(super) fn single_literal(&mut self, value: f32) -> ScalarValue {
        let literal = self.literal(ScalarKind::Single, format!("{:08x}", value.to_bits()));
        self.slots
            .known_singles
            .insert(literal.slot, value.to_bits());
        literal
    }

    /// A String heap constant, remembered so later operations can fold it.
    pub(super) fn string_literal(&mut self, text: &str) -> ScalarValue {
        let literal = self.literal(ScalarKind::String, text.to_owned());
        let units: Arc<[u16]> = text.encode_utf16().collect();
        self.slots.known_strings.insert(literal.slot, units);
        literal
    }

    /// A String heap constant that holds a lone surrogate. Its initializer is escaped code units
    /// that `render_artifact` writes back as `\uXXXX`.
    pub(super) fn lone_surrogate_string_literal(&mut self, units: &Arc<[u16]>) -> ScalarValue {
        let literal = self.push_literal(ScalarKind::String, lone_surrogate_initializer(units));
        self.slots.known_strings.insert(literal.slot, units.clone());
        literal
    }

    /// An Int32 or Boolean heap constant for a source literal, remembered so a call taking it as an
    /// argument can fold. Like every literal its cell is never written.
    pub(super) fn constant_scalar(&mut self, constant: Const) -> ScalarValue {
        let literal = match constant {
            Const::I32(number) => self.literal(ScalarKind::UdonInt, number.to_string()),
            Const::Bool(flag) => self.literal(ScalarKind::Boolean, flag.to_string()),
            _ => unreachable!("only Int32 and Boolean source literals are recorded here"),
        };
        self.record_constant(literal.slot, &constant);
        literal
    }

    /// A heap constant for a folded result, or `None` for a type this does not model.
    pub(super) fn constant_literal(&mut self, constant: &Const) -> Option<ScalarValue> {
        let literal = match constant {
            Const::I32(number) => self.literal(ScalarKind::UdonInt, number.to_string()),
            Const::Bool(flag) => self.literal(ScalarKind::Boolean, flag.to_string()),
            Const::I64(_) => {
                return Some(self.wide_literal(ScalarKind::UdonLong, constant.clone()));
            }
            Const::U32(_) => {
                return Some(self.wide_literal(ScalarKind::UdonUInt, constant.clone()));
            }
            Const::U64(_) => {
                return Some(self.wide_literal(ScalarKind::UdonULong, constant.clone()));
            }
            Const::U8(_) => return Some(self.wide_literal(ScalarKind::UdonByte, constant.clone())),
            Const::F64(number) if !number.is_nan() => self.number_literal(*number),
            Const::F32(number) if !number.is_nan() => return Some(self.single_literal(*number)),
            // A lone surrogate has no spelling in a heap initializer, so that result runs at run time.
            Const::String(text) => {
                return Some(self.string_literal(&String::from_utf16(text).ok()?));
            }
            _ => return None,
        };
        self.record_constant(literal.slot, constant);
        Some(literal)
    }

    /// Runs an extern whose inputs are all proved constants with the fold
    /// bindings and returns its result as a heap constant. A fault, a refused
    /// signature, a void result or a NaN is left to run at run time.
    pub(super) fn fold_extern(
        &mut self,
        signature: &str,
        inputs: &[SlotId],
    ) -> Option<ScalarValue> {
        let result = self.fold_constant(signature, inputs)?;
        self.constant_literal(&result)
    }

    /// The value of an extern whose inputs are all proved constants, evaluated by the VM's
    /// registry when the fold guard admits the operands; `None` when an input is unknown or the call faults, is refused or is void.
    fn fold_constant(&self, signature: &str, inputs: &[SlotId]) -> Option<Const> {
        if self.no_fold {
            return None;
        }
        let arguments = inputs
            .iter()
            .map(|input| self.slot_constant(*input))
            .collect::<Option<Vec<_>>>()?;
        let arguments: Vec<VmValue> = arguments.iter().map(Const::to_vm).collect();
        Const::from_vm(fold_bindings::call(signature, &arguments)?)
    }

    /// Like `fold_extern`, for a native call whose result type is `ty`: a scalar result is a
    /// literal, so the call emits nothing.
    pub(super) fn fold_native(
        &mut self,
        signature: &str,
        inputs: &[SlotId],
        ty: ValueType,
    ) -> Option<Value> {
        let result = self.fold_constant(signature, inputs)?;
        let literal = self.constant_literal(&result)?;
        (ValueType::plain(literal.kind) == ty).then(|| literal.into())
    }

    /// Folds into a slot the caller already allocated: the constant is copied in, which
    /// is what the extern's write would have left. The slot may be written on one path
    /// only or hold other values elsewhere, so it is not remembered as constant.
    pub(super) fn fold_into_output(
        &mut self,
        signature: &str,
        inputs: &[SlotId],
        output: SlotId,
    ) -> bool {
        let Some(folded) = self.fold_extern(signature, inputs) else {
            return false;
        };
        if self.buffer.heap[folded.slot.0].ty != self.buffer.heap[output.0].ty {
            return false;
        }
        self.copy(folded.slot, output);
        true
    }
}
