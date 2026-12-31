mod handler;
pub(crate) use handler::declare_handled;
pub use handler::{Handler, HandlerRow, handler};
mod arrays;
mod bindings;
pub use bindings::DotnetBindings;
mod string_externs;
pub use string_externs::MAX_STRING_UNITS;
mod convert_externs;
mod integer_text_externs;
mod numeric_externs;
mod string_concat;
pub use string_concat::register_string_concat;
mod string_join;
pub use string_join::register_string_join;

use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

mod object_convert;
pub use object_convert::{CulturePolicy, ObjectConversion, register_object_conversion};

mod char_to_int32;
pub use char_to_int32::{register_char_to_int32, register_int32_to_char};

mod string_to_char_array;
pub use string_to_char_array::{
    register as register_string_to_char_array,
    register_whole as register_string_to_char_array_whole,
};

mod truncate;
pub use truncate::register_truncate_double;

mod conversion;
pub use conversion::register_integer_conversion;

mod string_equality;
pub use string_equality::{
    StringEqualityModel, register_string_equality, register_string_inequality,
};

mod string_search;
pub use string_search::{
    register_string_index_of_ordinal, register_string_to_lower_invariant,
    register_string_to_upper_invariant, register_string_trim,
};

mod string_members;
pub use string_members::{
    register_char_to_string, register_string_compare_ordinal, register_string_replace,
    register_string_substring,
};

mod convert_round;
pub use convert_round::{
    register_convert_to_int32_double, register_convert_to_int64_double,
    register_convert_to_uint32_double, register_uint32_to_double,
};
mod integer_math;
pub use integer_math::{IntegerBound, register_int32_negate, register_integer_bound};
mod float_arithmetic;
pub use float_arithmetic::{FloatArithmetic, register_float_arithmetic};
mod double_math;
mod reference_equals;
pub use double_math::{DoubleMath, register_double_math};
pub use reference_equals::register_reference_equals;
mod integer_to_string;
pub use integer_to_string::{
    register_culture_invariant, register_integer_to_string, register_integer_to_string_invariant,
};

mod string_length;
pub use string_length::register_string_length;

mod float_ops;
pub use float_ops::{register_int32_to_double, register_single_to_double};
mod compare;
pub use compare::{
    BinaryPrimitive, Comparison, FloatType, register_binary_primitive, register_bitwise_not,
    register_float_comparison,
};

#[derive(Clone, Copy)]
pub enum IntegerType {
    U8,
    U16,
    I32,
    U32,
    I64,
    U64,
}
#[derive(Clone, Copy)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}
#[derive(Clone, Copy)]
pub enum Overflow {
    Checked,
    Unchecked,
}

/// For narrow operands the result is explicitly narrowed, as in a C# compound
/// assignment or cast. This does not assert any Udon extern exists.
pub fn register_integer<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: IntegerType,
    op: Arithmetic,
    mode: Overflow,
) -> Result<(), RegistrationError> {
    macro_rules! select_op {
        ($t:ty, $checked:expr) => {
            match op {
                Arithmetic::Add => integer::<H, $t, 0, $checked>,
                Arithmetic::Subtract => integer::<H, $t, 1, $checked>,
                Arithmetic::Multiply => integer::<H, $t, 2, $checked>,
                Arithmetic::Divide => integer::<H, $t, 3, $checked>,
                Arithmetic::Remainder => integer::<H, $t, 4, $checked>,
            }
        };
    }
    macro_rules! select_mode {
        ($t:ty) => {
            match mode {
                Overflow::Checked => select_op!($t, true),
                Overflow::Unchecked => select_op!($t, false),
            }
        };
    }
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match ty {
        IntegerType::U8 => select_mode!(u8),
        IntegerType::U16 => select_mode!(u16),
        IntegerType::I32 => select_mode!(i32),
        IntegerType::U32 => select_mode!(u32),
        IntegerType::I64 => select_mode!(i64),
        IntegerType::U64 => select_mode!(u64),
    };
    r.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    })
}

// U16 carries both Char and UInt16. Object storage needs an explicit box to
// retain that distinction; this is a host model, not a claim about Unity ABI.
fn read_integer<H, T: Integer>(c: &Context<H>, address: u32) -> Result<Option<T>, Error> {
    Ok(read_integer_value(c, address, T::NAME)?.and_then(T::extract))
}

fn read_integer_value<H>(c: &Context<H>, address: u32, name: &str) -> Result<Option<Value>, Error> {
    let slot = c.heap.get_ref(address)?;
    if name != "System.UInt16" {
        return Ok(Some(slot.value.clone()));
    }
    let value = if !slot.declared_type.opaque && slot.declared_type.name.as_ref() == name {
        &slot.value
    } else {
        return Ok(None);
    };
    Ok(Some(value.clone()))
}

trait Integer: Copy {
    const NAME: &'static str;
    fn extract(v: Value) -> Option<Self>;
    fn value(self) -> Value;
    fn calculate<const OP: u8, const CHECKED: bool>(self, rhs: Self) -> Result<Self, &'static str>;
}
macro_rules! implement_integer {
    ($ty:ty, $variant:ident, $name:literal, $wide:ty, $promoted:expr) => {
        impl Integer for $ty {
            const NAME: &'static str = $name;
            fn extract(v: Value) -> Option<Self> {
                if let Value::$variant(v) = v {
                    Some(v)
                } else {
                    None
                }
            }
            fn value(self) -> Value {
                Value::$variant(self)
            }
            fn calculate<const OP: u8, const CHECKED: bool>(
                self,
                rhs: Self,
            ) -> Result<Self, &'static str> {
                if OP >= 3 {
                    if rhs == 0 {
                        return Err("DivideByZeroException");
                    }
                    if $promoted {
                        let v: $wide = if OP == 3 {
                            (self as $wide) / (rhs as $wide)
                        } else {
                            (self as $wide) % (rhs as $wide)
                        };
                        return if CHECKED {
                            <$ty>::try_from(v).map_err(|_| "OverflowException")
                        } else {
                            Ok(v as $ty)
                        };
                    }
                    return if OP == 3 {
                        self.checked_div(rhs)
                    } else {
                        self.checked_rem(rhs)
                    }
                    .ok_or("OverflowException");
                }
                if CHECKED {
                    match OP {
                        0 => self.checked_add(rhs),
                        1 => self.checked_sub(rhs),
                        _ => self.checked_mul(rhs),
                    }
                    .ok_or("OverflowException")
                } else {
                    Ok(match OP {
                        0 => self.wrapping_add(rhs),
                        1 => self.wrapping_sub(rhs),
                        _ => self.wrapping_mul(rhs),
                    })
                }
            }
        }
    };
}
implement_integer!(u8, U8, "System.Byte", i32, true);
implement_integer!(u16, U16, "System.UInt16", i32, true);
implement_integer!(i32, I32, "System.Int32", i64, false);
implement_integer!(u32, U32, "System.UInt32", i64, false);
implement_integer!(i64, I64, "System.Int64", i128, false);
implement_integer!(u64, U64, "System.UInt64", i128, false);
fn integer<H, T: Integer, const OP: u8, const CHECKED: bool>(
    c: &mut Context<H>,
    a: &[u32],
) -> Result<(), Error> {
    let x = read_integer::<H, T>(c, a[0])?.ok_or("integer type mismatch")?;
    let y = read_integer::<H, T>(c, a[1])?.ok_or("integer type mismatch")?;
    let result = x.calculate::<OP, CHECKED>(y).map_err(str::to_owned)?;
    write(c, a[2], result.value(), T::NAME)
}

/// The caller must establish the exact signature and its availability in Udon.
#[derive(Clone, Copy)]
pub enum Operation {
    BoolAnd,
    BoolOr,
    BoolXor,
    BoolEqual,
    BoolNot,
}

pub fn register<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    op: Operation,
) -> Result<(), RegistrationError> {
    let (argument_count, handler): (_, typeudon_fold_vm::registry::Handler<Context<H>>) = match op {
        Operation::BoolAnd => (3, and::<H>),
        Operation::BoolOr => (3, or::<H>),
        Operation::BoolXor => (3, xor::<H>),
        Operation::BoolEqual => (3, equal::<H>),
        Operation::BoolNot => (2, not::<H>),
    };
    registry.register(Entry {
        signature: signature.into(),
        argument_count,
        handler,
    })
}

fn boolean<H>(c: &Context<H>, a: u32) -> Result<bool, Error> {
    match c.heap.get_value(a)? {
        Value::Bool(v) => Ok(v),
        _ => Err("expected Boolean".into()),
    }
}

enum Output<'a> {
    RetypeObject(&'a str),
    KeepDeclared(&'a str),
    Exact(&'a str, &'static str),
    ObjectElement,
}

fn write<H>(c: &mut Context<H>, a: u32, v: Value, ty: &str) -> Result<(), Error> {
    store(c, a, v, Output::RetypeObject(ty))
}

fn store<H>(
    c: &mut Context<H>,
    address: u32,
    value: Value,
    output: Output<'_>,
) -> Result<(), Error> {
    let declared = &c.heap.get_ref(address)?.declared_type;
    let name = declared.name.as_ref();
    let object = name == "System.Object";
    let fits = !declared.opaque
        && match output {
            Output::RetypeObject(ty) | Output::KeepDeclared(ty) => object || name == ty,
            Output::Exact(ty, _) => name == ty,
            Output::ObjectElement => object || arrays::element_fits(name, &value),
        };
    if !fits {
        return Err(match output {
            Output::Exact(_, message) => message,
            _ => "output type mismatch",
        }
        .into());
    }
    match output {
        Output::RetypeObject(ty) => c.heap.set_named(address, value, ty),
        Output::Exact(ty, _) => c.heap.set(address, value, ty),
        Output::KeepDeclared(_) | Output::ObjectElement => {
            c.heap.set(address, value, declared.clone())
        }
    }
}

fn and<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (boolean(c, a[0])?, boolean(c, a[1])?);
    write(c, a[2], Value::Bool(x & y), "System.Boolean")
}
fn or<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (boolean(c, a[0])?, boolean(c, a[1])?);
    write(c, a[2], Value::Bool(x | y), "System.Boolean")
}
fn xor<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (boolean(c, a[0])?, boolean(c, a[1])?);
    write(c, a[2], Value::Bool(x ^ y), "System.Boolean")
}
fn equal<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (boolean(c, a[0])?, boolean(c, a[1])?);
    write(c, a[2], Value::Bool(x == y), "System.Boolean")
}
fn not<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let x = boolean(c, a[0])?;
    write(c, a[1], Value::Bool(!x), "System.Boolean")
}
