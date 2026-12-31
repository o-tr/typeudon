//! The `System.Convert` numeric conversions the Udon editor exposes. None folds:
//! the documentation does not define every result, and one result must not
//! depend on where the compiler ran.
use crate::{Handler, IntegerType, ObjectConversion, declare_handled};
declare_handled!(
    Handler::ConvertToInt64Double,
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemDouble__SystemInt64",
    options {
        exactness: typeudon_fold_vm::Exactness::IntegralInInt64Range
    }
);
declare_handled!(
    Handler::ConvertToUInt32Double,
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemDouble__SystemUInt32",
    options {
        exactness: typeudon_fold_vm::Exactness::IntegralInInt64Range
    }
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemDouble__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToByte__SystemDouble__SystemByte"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemDouble__SystemUInt16"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemSingle__SystemInt32"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemDouble__SystemSingle"
);
declare_handled!(
    Handler::SingleToDouble,
    Pure,
    true,
    "SystemConvert.__ToDouble__SystemSingle__SystemDouble"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemByte__SystemDouble"
);
declare_handled!(
    Handler::UInt32ToDouble,
    Pure,
    true,
    "SystemConvert.__ToDouble__SystemUInt32__SystemDouble"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemInt64__SystemDouble"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemUInt16__SystemDouble"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemByte__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemInt64__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemByte__SystemInt64"
);
declare_handled!(
    Handler::Int32ToChar,
    Pure,
    true,
    "SystemConvert.__ToChar__SystemInt32__SystemChar"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemObject__SystemUInt32"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemObject__SystemInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemObject__SystemSingle"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToByte__SystemObject__SystemByte"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToChar__SystemObject__SystemChar"
);
// A conversion between the same integer type, or to a wider one, cannot overflow;
// the .NET documentation defines both as the value itself.
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemInt32__SystemInt64"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemInt32__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemByte__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemByte__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemByte__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U8,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemByte__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemByte__SystemSingle"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemUInt16__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemUInt16__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemUInt16__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemUInt16__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemUInt16__SystemInt64"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U16,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemUInt16__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemUInt16__SystemSingle"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemInt32__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemInt32__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemInt32__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I32,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemInt32__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemInt32__SystemSingle"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemUInt32__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemUInt32__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemUInt32__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemUInt32__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemUInt32__SystemInt64"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U32,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemUInt32__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemUInt32__SystemSingle"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemInt64__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemInt64__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemInt64__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemInt64__SystemInt64"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::I64,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemInt64__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemInt64__SystemSingle"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::U8
    },
    Pure,
    false,
    "SystemConvert.__ToByte__SystemUInt64__SystemByte"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::U16
    },
    Pure,
    false,
    "SystemConvert.__ToUInt16__SystemUInt64__SystemUInt16"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::I32
    },
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemUInt64__SystemInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::U32
    },
    Pure,
    false,
    "SystemConvert.__ToUInt32__SystemUInt64__SystemUInt32"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::I64
    },
    Pure,
    false,
    "SystemConvert.__ToInt64__SystemUInt64__SystemInt64"
);
declare_handled!(
    Handler::IntegerConversion {
        source: IntegerType::U64,
        destination: IntegerType::U64
    },
    Pure,
    false,
    "SystemConvert.__ToUInt64__SystemUInt64__SystemUInt64"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemUInt64__SystemSingle"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemUInt64__SystemDouble"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToSingle__SystemSingle__SystemSingle"
);
typeudon_fold_vm::declare!(
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemDouble__SystemDouble"
);

// Why this one folds: every Char is its UTF-16 code unit, which an Int32 holds.
declare_handled!(
    Handler::CharToInt32,
    Pure,
    true,
    "SystemConvert.__ToInt32__SystemChar__SystemInt32"
);
declare_handled!(
    Handler::ConvertToInt32Double,
    Pure,
    false,
    "SystemConvert.__ToInt32__SystemDouble__SystemInt32",
    options {
        exactness: typeudon_fold_vm::Exactness::IntegralInRange
    }
);
declare_handled!(
    Handler::Int32ToDouble,
    Pure,
    false,
    "SystemConvert.__ToDouble__SystemInt32__SystemDouble",
    options {
        exactness: typeudon_fold_vm::Exactness::NotNan
    }
);
declare_handled!(
    Handler::TruncateDouble,
    Pure,
    true,
    "SystemMath.__Truncate__SystemDouble__SystemDouble"
);

// `Convert.ToX(Object)` answers by the invariant culture.
declare_handled!(
    Handler::ObjectConversion(ObjectConversion::Boolean),
    Pure,
    true,
    "SystemConvert.__ToBoolean__SystemObject__SystemBoolean"
);
declare_handled!(
    Handler::ObjectConversion(ObjectConversion::Double),
    Pure,
    true,
    "SystemConvert.__ToDouble__SystemObject__SystemDouble"
);
declare_handled!(
    Handler::ObjectConversion(ObjectConversion::Int32),
    Pure,
    true,
    "SystemConvert.__ToInt32__SystemObject__SystemInt32"
);
// A returned managed string charges the live text budget, so the call writes.
declare_handled!(
    Handler::ObjectConversion(ObjectConversion::String),
    Writes,
    true,
    "SystemConvert.__ToString__SystemObject__SystemString",
    options { run_local: true }
);
