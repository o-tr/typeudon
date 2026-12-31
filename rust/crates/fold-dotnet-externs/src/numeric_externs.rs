//! The operators of the System numeric types and Boolean, and the `System.Math`
//! members on Double.
//!
//! Integer `+`, `-`, `*` and `Int32` negation wrap. Only the `Int32`
//! `op_Remainder` is declared for folding. Division and remainder throw on a zero divisor
//! and on `MinValue / -1` in both overflow modes.
//!
//! Integer and Boolean operators, the float comparisons, float `+ - * /` and the exact `System.Math` members on Double fold: the language
//! defines them (IEEE 754 binary32/binary64).
use crate::{
    Arithmetic, BinaryPrimitive, Comparison, DoubleMath, FloatArithmetic, FloatType, Handler,
    IntegerBound, IntegerType, Operation, Overflow, declare_handled,
};
use typeudon_fold_vm::declare;

/// `$member` of `$ty` over two operands of `$ty`, evaluated by `$handler`.
macro_rules! binary {
    ($ty:literal, $member:literal, $handler:expr, $result:literal, $foldable:literal) => {
        declare_handled!(
            $handler,
            Pure,
            $foldable,
            concat!(
                "System", $ty, ".__", $member, "__System", $ty, "_System", $ty, "__System", $result
            )
        );
    };
}

macro_rules! integer_comparisons {
    ($ty:literal, $t:ident) => {
        binary!($ty, "op_Equality", primitive!($t, Equal), "Boolean", true);
        binary!(
            $ty,
            "op_Inequality",
            primitive!($t, NotEqual),
            "Boolean",
            true
        );
        binary!($ty, "op_LessThan", primitive!($t, Less), "Boolean", true);
        binary!(
            $ty,
            "op_LessThanOrEqual",
            primitive!($t, LessEqual),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_GreaterThan",
            primitive!($t, Greater),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_GreaterThanOrEqual",
            primitive!($t, GreaterEqual),
            "Boolean",
            true
        );
    };
}

macro_rules! float_comparisons {
    ($ty:literal, $t:ident) => {
        binary!(
            $ty,
            "op_Equality",
            float_comparison!($t, Equal),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_Inequality",
            float_comparison!($t, NotEqual),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_LessThan",
            float_comparison!($t, Less),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_LessThanOrEqual",
            float_comparison!($t, LessEqual),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_GreaterThan",
            float_comparison!($t, Greater),
            "Boolean",
            true
        );
        binary!(
            $ty,
            "op_GreaterThanOrEqual",
            float_comparison!($t, GreaterEqual),
            "Boolean",
            true
        );
    };
}

macro_rules! primitive {
    ($t:ident, $operation:ident) => {
        Handler::Primitive {
            ty: IntegerType::$t,
            operation: BinaryPrimitive::$operation,
        }
    };
}

macro_rules! float_comparison {
    ($t:ident, $comparison:ident) => {
        Handler::FloatComparison {
            ty: FloatType::$t,
            comparison: Comparison::$comparison,
        }
    };
}

macro_rules! integer_arithmetic {
    ($t:ident, $arithmetic:ident, $mode:ident) => {
        Handler::Integer {
            ty: IntegerType::$t,
            arithmetic: Arithmetic::$arithmetic,
            mode: Overflow::$mode,
        }
    };
}

macro_rules! float_arithmetic {
    ($t:ident, $arithmetic:ident) => {
        Handler::FloatArithmetic {
            ty: FloatType::$t,
            arithmetic: FloatArithmetic::$arithmetic,
        }
    };
}

macro_rules! integer {
    ($ty:literal, $t:ident) => {
        integer_comparisons!($ty, $t);
        binary!($ty, "op_LogicalAnd", primitive!($t, And), $ty, true);
        binary!($ty, "op_LogicalOr", primitive!($t, Or), $ty, true);
        binary!($ty, "op_LogicalXor", primitive!($t, Xor), $ty, true);
        binary!(
            $ty,
            "op_Addition",
            integer_arithmetic!($t, Add, Unchecked),
            $ty,
            true
        );
        binary!(
            $ty,
            "op_Subtraction",
            integer_arithmetic!($t, Subtract, Unchecked),
            $ty,
            true
        );
        binary!(
            $ty,
            "op_Multiplication",
            integer_arithmetic!($t, Multiply, Unchecked),
            $ty,
            true
        );
        // Division by zero and `MinValue / -1` stop the program.
        binary!(
            $ty,
            "op_Division",
            integer_arithmetic!($t, Divide, Checked),
            $ty,
            true
        );
        declare_handled!(
            primitive!($t, LeftShift),
            Pure,
            true,
            concat!(
                "System",
                $ty,
                ".__op_LeftShift__System",
                $ty,
                "_SystemInt32__System",
                $ty
            )
        );
        declare_handled!(
            primitive!($t, RightShift),
            Pure,
            true,
            concat!(
                "System",
                $ty,
                ".__op_RightShift__System",
                $ty,
                "_SystemInt32__System",
                $ty
            )
        );
    };
}

integer!("Int32", I32);
integer!("UInt32", U32);
integer!("Int64", I64);
integer!("UInt64", U64);

macro_rules! math_bounds {
    ($ty:literal, $t:ident) => {
        declare_handled!(
            Handler::IntegerBound {
                ty: IntegerType::$t,
                bound: IntegerBound::Min
            },
            Pure,
            true,
            concat!(
                "SystemMath.__Min__System",
                $ty,
                "_System",
                $ty,
                "__System",
                $ty
            )
        );
        declare_handled!(
            Handler::IntegerBound {
                ty: IntegerType::$t,
                bound: IntegerBound::Max
            },
            Pure,
            true,
            concat!(
                "SystemMath.__Max__System",
                $ty,
                "_System",
                $ty,
                "__System",
                $ty
            )
        );
    };
}

math_bounds!("Int32", I32);
math_bounds!("UInt32", U32);
math_bounds!("Int64", I64);
math_bounds!("UInt64", U64);

declare!(
    Reads,
    false,
    "SystemBitConverter.__ToInt32__SystemByteArray_SystemInt32__SystemInt32"
);
declare!(
    Reads,
    false,
    "SystemBitConverter.__ToUInt32__SystemByteArray_SystemInt32__SystemUInt32"
);
declare!(
    Reads,
    false,
    "SystemBitConverter.__ToUInt64__SystemByteArray_SystemInt32__SystemUInt64"
);

// Only the Int32 `op_Remainder` is declared for folding; the others stay unfolded.
declare_handled!(
    Handler::Integer {
        ty: IntegerType::I32,
        arithmetic: Arithmetic::Remainder,
        mode: Overflow::Checked
    },
    Pure,
    true,
    "SystemInt32.__op_Remainder__SystemInt32_SystemInt32__SystemInt32"
);
declare_handled!(
    Handler::Int32Negate,
    Pure,
    true,
    "SystemInt32.__op_UnaryMinus__SystemInt32__SystemInt32"
);

macro_rules! float {
    ($ty:literal, $t:ident) => {
        float_comparisons!($ty, $t);
        binary!($ty, "op_Addition", float_arithmetic!($t, Add), $ty, true);
        binary!(
            $ty,
            "op_Subtraction",
            float_arithmetic!($t, Subtract),
            $ty,
            true
        );
        binary!(
            $ty,
            "op_Multiplication",
            float_arithmetic!($t, Multiply),
            $ty,
            true
        );
        binary!($ty, "op_Division", float_arithmetic!($t, Divide), $ty, true);
        // ECMAScript `Number::remainder`: a truncating fmod, exact for every operand pair.
        binary!(
            $ty,
            "op_Remainder",
            float_arithmetic!($t, Remainder),
            $ty,
            true
        );
    };
}

float!("Single", F32);
float!("Double", F64);

declare_handled!(
    Handler::DoubleMath(DoubleMath::Min),
    Pure,
    true,
    "SystemMath.__Min__SystemDouble_SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Max),
    Pure,
    true,
    "SystemMath.__Max__SystemDouble_SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Abs),
    Pure,
    true,
    "SystemMath.__Abs__SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Ceiling),
    Pure,
    true,
    "SystemMath.__Ceiling__SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Floor),
    Pure,
    true,
    "SystemMath.__Floor__SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Sqrt),
    Pure,
    true,
    "SystemMath.__Sqrt__SystemDouble__SystemDouble"
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Pow),
    Pure,
    false,
    "SystemMath.__Pow__SystemDouble_SystemDouble__SystemDouble",
    options {
        exactness: typeudon_fold_vm::Exactness::ExactPower
    }
);
declare_handled!(
    Handler::DoubleMath(DoubleMath::Negate),
    Pure,
    true,
    "SystemDouble.__op_UnaryMinus__SystemDouble__SystemDouble"
);

macro_rules! boolean {
    ($operation:ident, $member:literal, $arguments:literal) => {
        declare_handled!(
            Handler::Bool(Operation::$operation),
            Pure,
            true,
            concat!(
                "SystemBoolean.__",
                $member,
                "__",
                $arguments,
                "__SystemBoolean"
            )
        );
    };
}

boolean!(BoolEqual, "op_Equality", "SystemBoolean_SystemBoolean");
boolean!(BoolXor, "op_Inequality", "SystemBoolean_SystemBoolean");
boolean!(BoolAnd, "op_LogicalAnd", "SystemBoolean_SystemBoolean");
boolean!(BoolOr, "op_LogicalOr", "SystemBoolean_SystemBoolean");
boolean!(BoolXor, "op_LogicalXor", "SystemBoolean_SystemBoolean");
boolean!(BoolNot, "op_UnaryNegation", "SystemBoolean");

// These value operations have a target-runtime contract, but no evaluator in this crate.
// They are never constant-folded by these declarations.
typeudon_fold_vm::declare_runtime!(
    Pure,
    [
        "SystemDouble.__get_NaN__SystemDouble",
        "SystemSingle.__get_NaN__SystemSingle",
        "SystemMath.__Acos__SystemDouble__SystemDouble",
        "SystemMath.__Asin__SystemDouble__SystemDouble",
        "SystemMath.__Atan__SystemDouble__SystemDouble",
        "SystemMath.__Atan2__SystemDouble_SystemDouble__SystemDouble",
        "SystemMath.__Cos__SystemDouble__SystemDouble",
        "SystemMath.__Cosh__SystemDouble__SystemDouble",
        "SystemMath.__Exp__SystemDouble__SystemDouble",
        "SystemMath.__Log__SystemDouble__SystemDouble",
        "SystemMath.__Log10__SystemDouble__SystemDouble",
        "SystemMath.__Sin__SystemDouble__SystemDouble",
        "SystemMath.__Sinh__SystemDouble__SystemDouble",
        "SystemMath.__Tan__SystemDouble__SystemDouble",
        "SystemMath.__Tanh__SystemDouble__SystemDouble",
    ]
);
typeudon_fold_vm::declare_runtime!(
    Reads,
    ["SystemBitConverter.__ToUInt16__SystemByteArray_SystemInt32__SystemUInt16",]
);
