//! Compact storage for arrays whose elements use a homogeneous primitive representation.
use std::ops::Range;

use crate::containers::allocation_failed;
use crate::error::Result;
use crate::udon_type::{Class, UdonType};
use crate::value::Value;

fn reserved<T>(len: usize) -> Result<Vec<T>> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| allocation_failed())?;
    Ok(values)
}

/// The zero of a primitive element type, whose variant picks the storage.
fn zero_of(element_type: &str) -> Option<Value> {
    UdonType::of_core(element_type)
        .filter(|row| row.class == Class::Primitive)
        .map(|row| (row.zero)())
}

macro_rules! storage {
    ($($variant:ident($ty:ty);)*) => {
        pub(crate) enum ArrayValues {
            General(Vec<Value>),
            $($variant(Vec<$ty>),)*
        }

        impl ArrayValues {
            pub(crate) fn new(element_type: &str, values: Vec<Value>) -> Self {
                match zero_of(element_type) {
                    $(Some(Value::$variant(_)) if values.iter().all(|value| matches!(value, Value::$variant(_))) => {
                        // The caller already owns a usable buffer. A failed
                        // optional representation change must not abort allocation.
                        let Ok(mut compact) = reserved(values.len()) else {
                            return Self::General(values);
                        };
                        compact.extend(values.iter().map(|value| match value {
                            Value::$variant(value) => *value,
                            _ => unreachable!(),
                        }));
                        Self::$variant(compact)
                    })*
                    _ => Self::General(values),
                }
            }

            pub(crate) fn collect(element_type: &str, mut values: impl ExactSizeIterator<Item = Value>) -> Result<Self> {
                let len = values.len();
                match zero_of(element_type) {
                    $(Some(Value::$variant(_)) => {
                        let mut compact = reserved(len)?;
                        while let Some(value) = values.next() {
                            match value {
                                Value::$variant(value) => compact.push(value),
                                other => {
                                    let mut general = reserved(len)?;
                                    general.extend(compact.into_iter().map(Value::$variant));
                                    general.push(other);
                                    general.extend(values);
                                    return Ok(Self::General(general));
                                }
                            }
                        }
                        Ok(Self::$variant(compact))
                    })*
                    _ => {
                        let mut general = reserved(len)?;
                        general.extend(values);
                        Ok(Self::General(general))
                    }
                }
            }

            pub(crate) fn filled(element_type: &str, len: usize, value: Value) -> Result<Self> {
                match (zero_of(element_type), value) {
                    $((Some(Value::$variant(_)), Value::$variant(value)) => {
                        let mut values = reserved(len)?;
                        values.resize(len, value);
                        Ok(Self::$variant(values))
                    })*
                    (_, value) => {
                        let mut values = reserved(len)?;
                        values.resize(len, value);
                        Ok(Self::General(values))
                    }
                }
            }

            pub(crate) fn len(&self) -> usize {
                match self {
                    Self::General(values) => values.len(),
                    $(Self::$variant(values) => values.len(),)*
                }
            }

            pub(crate) fn capacity(&self) -> usize {
                match self {
                    Self::General(values) => values.capacity(),
                    $(Self::$variant(values) => values.capacity(),)*
                }
            }

            pub(crate) fn get(&self, index: usize) -> Option<Value> {
                match self {
                    Self::General(values) => values.get(index).cloned(),
                    $(Self::$variant(values) => values.get(index).copied().map(Value::$variant),)*
                }
            }

            pub(crate) fn general(&self) -> Option<&[Value]> {
                match self {
                    Self::General(values) => Some(values),
                    _ => None,
                }
            }

            pub(crate) fn take_general(&mut self) -> Vec<Value> {
                match self {
                    Self::General(values) => std::mem::take(values),
                    _ => Vec::new(),
                }
            }

            fn accepts(&self, value: &Value) -> bool {
                match self {
                    Self::General(_) => true,
                    $(Self::$variant(_) => matches!(value, Value::$variant(_)),)*
                }
            }

            // Array's value API also allows heterogeneous contents. Keep that behavior,
            // including reference tracking, rather than enforcing a new type check here.
            fn promote(&mut self) -> Result<()> {
                if self.general().is_none() {
                    let mut general = reserved(self.len())?;
                    match self {
                        $(Self::$variant(values) => general.extend(values.iter().copied().map(Value::$variant)),)*
                        Self::General(_) => unreachable!(),
                    }
                    *self = Self::General(general);
                }
                Ok(())
            }

            pub(crate) fn prepare_value(&mut self, value: &Value) -> Result<()> {
                if !self.accepts(value) {
                    self.promote()?;
                }
                Ok(())
            }

            pub(crate) fn prepare_copy(&mut self, source: &Self, range: Range<usize>) -> Result<()> {
                if self.general().is_some() || range.is_empty() {
                    return Ok(());
                }
                let compatible = match (&*self, source) {
                    $((Self::$variant(_), Self::$variant(_)) => true,)*
                    (_, Self::General(values)) => values[range].iter().all(|value| self.accepts(value)),
                    _ => false,
                };
                if !compatible {
                    self.promote()?;
                }
                Ok(())
            }

            pub(crate) fn set(&mut self, index: usize, value: Value) {
                match (self, value) {
                    (Self::General(values), value) => values[index] = value,
                    $((Self::$variant(values), Value::$variant(value)) => values[index] = value,)*
                    _ => unreachable!("storage must be prepared before writing"),
                }
            }

            pub(crate) fn fill(&mut self, range: Range<usize>, value: Value) {
                match (self, value) {
                    (Self::General(values), value) => values[range].fill(value),
                    $((Self::$variant(values), Value::$variant(value)) => values[range].fill(value),)*
                    _ => unreachable!("storage must be prepared before writing"),
                }
            }

            pub(crate) fn reverse(&mut self, range: Range<usize>) {
                match self {
                    Self::General(values) => values[range].reverse(),
                    $(Self::$variant(values) => values[range].reverse(),)*
                }
            }

            pub(crate) fn copy_within(&mut self, source: Range<usize>, start: usize) {
                match self {
                    Self::General(values) => {
                        if start <= source.start {
                            for (offset, index) in source.enumerate() {
                                values[start + offset] = values[index].clone();
                            }
                        } else {
                            for (offset, index) in source.enumerate().rev() {
                                values[start + offset] = values[index].clone();
                            }
                        }
                    }
                    $(Self::$variant(values) => values.copy_within(source, start),)*
                }
            }

            pub(crate) fn copy_from(&mut self, source: &Self, range: Range<usize>, start: usize) {
                if range.is_empty() {
                    return;
                }
                let end = start + range.len();
                match (self, source) {
                    (Self::General(target), Self::General(source)) =>
                        target[start..end].clone_from_slice(&source[range]),
                    $((Self::$variant(target), Self::$variant(source)) =>
                        target[start..end].copy_from_slice(&source[range]),)*
                    (target, source) => {
                        for (offset, index) in range.enumerate() {
                            target.set(start + offset, source.get(index).unwrap());
                        }
                    }
                }
            }
        }
    };
}

storage! {
    Bool(bool);
    U8(u8);
    I8(i8);
    I16(i16);
    U16(u16);
    I32(i32);
    U32(u32);
    I64(i64);
    U64(u64);
    F32(f32);
    F64(f64);
}

impl Default for ArrayValues {
    fn default() -> Self {
        Self::General(Vec::new())
    }
}
