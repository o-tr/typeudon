//! `UnityEngine.Mathf`. Each evaluator in `ops` declines the operands whose result it does not fix.

pub(crate) mod kernels;
pub(crate) mod ops;

use crate::{Operands, Row, Value};

macro_rules! row {
    ($name:literal, $params:literal, $ret:literal, $fold:expr) => {
        Row {
            signature: concat!("UnityEngineMathf.__", $name, "__", $params, "__", $ret),
            purity: typeudon_fold_vm::Purity::Pure,
            fold: $fold,
            operands: Operands::Listed,
        }
    };
}

macro_rules! f1 {
    ($f:path) => {
        Some(|a: &[Value]| match a {
            [Value::F32(x)] => $f(*x).map(Value::F32),
            _ => None,
        })
    };
}
macro_rules! f2 {
    ($f:path) => {
        Some(|a: &[Value]| match a {
            [Value::F32(x), Value::F32(y)] => $f(*x, *y).map(Value::F32),
            _ => None,
        })
    };
}
macro_rules! f3 {
    ($f:path) => {
        Some(|a: &[Value]| match a {
            [Value::F32(x), Value::F32(y), Value::F32(z)] => $f(*x, *y, *z).map(Value::F32),
            _ => None,
        })
    };
}
macro_rules! i1 {
    ($f:path) => {
        Some(|a: &[Value]| match a {
            [Value::I32(x)] => $f(*x).map(Value::I32),
            _ => None,
        })
    };
}
macro_rules! i3 {
    ($f:path) => {
        Some(|a: &[Value]| match a {
            [Value::I32(x), Value::I32(y), Value::I32(z)] => $f(*x, *y, *z).map(Value::I32),
            _ => None,
        })
    };
}

pub static ROWS: &[Row] = &[
    // Float32 values of the reference page's documented formulas (degrees to radians and back). `PI` and the infinities are constants of
    // the language surface, not externs, so they have no row.
    Row {
        signature: "UnityEngineMathf.__get_Deg2Rad__SystemSingle",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: Some(|_| Some(Value::F32(0.017_453_292))),
        operands: Operands::Listed,
    },
    Row {
        signature: "UnityEngineMathf.__get_Rad2Deg__SystemSingle",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: Some(|_| Some(Value::F32(57.29578))),
        operands: Operands::Listed,
    },
    // Never folded: not uniquely defined by mathematics or the public documentation.
    Row {
        signature: "UnityEngineMathf.__get_Epsilon__SystemSingle",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: None,
        operands: Operands::Listed,
    },
    Row {
        signature: "UnityEngineMathf.__Approximately__SystemSingle_SystemSingle__SystemBoolean",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: None,
        operands: Operands::Listed,
    },
    Row {
        signature: "UnityEngineMathf.__PerlinNoise__SystemSingle_SystemSingle__SystemSingle",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: None,
        operands: Operands::Listed,
    },
    Row {
        signature: "UnityEngineMathf.__PerlinNoise1D__SystemSingle__SystemSingle",
        purity: typeudon_fold_vm::Purity::Pure,
        fold: None,
        operands: Operands::Listed,
    },
    row!("Sqrt", "SystemSingle", "SystemSingle", f1!(ops::sqrt)),
    row!("Abs", "SystemSingle", "SystemSingle", f1!(ops::abs)),
    row!("Floor", "SystemSingle", "SystemSingle", f1!(ops::floor)),
    row!("Ceil", "SystemSingle", "SystemSingle", f1!(ops::ceil)),
    row!("Round", "SystemSingle", "SystemSingle", f1!(ops::round)),
    row!(
        "Min",
        "SystemInt32_SystemInt32",
        "SystemInt32",
        Some(|a| match a {
            [Value::I32(x), Value::I32(y)] => Some(Value::I32(*x.min(y))),
            _ => None,
        })
    ),
    row!(
        "Max",
        "SystemInt32_SystemInt32",
        "SystemInt32",
        Some(|a| match a {
            [Value::I32(x), Value::I32(y)] => Some(Value::I32(*x.max(y))),
            _ => None,
        })
    ),
    row!("Sin", "SystemSingle", "SystemSingle", f1!(ops::sin)),
    row!("Cos", "SystemSingle", "SystemSingle", f1!(ops::cos)),
    row!("Tan", "SystemSingle", "SystemSingle", f1!(ops::tan)),
    row!("Asin", "SystemSingle", "SystemSingle", f1!(ops::asin)),
    row!("Acos", "SystemSingle", "SystemSingle", f1!(ops::acos)),
    row!("Atan", "SystemSingle", "SystemSingle", f1!(ops::atan)),
    row!(
        "Atan2",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::atan2)
    ),
    row!("Exp", "SystemSingle", "SystemSingle", f1!(ops::exp)),
    row!("Log", "SystemSingle", "SystemSingle", f1!(ops::log)),
    row!("Log10", "SystemSingle", "SystemSingle", f1!(ops::log10)),
    row!(
        "Lerp",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::lerp)
    ),
    row!(
        "LerpUnclamped",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::lerp_unclamped)
    ),
    row!(
        "RoundToInt",
        "SystemSingle",
        "SystemInt32",
        Some(|a| match a {
            [Value::F32(x)] => ops::round_to_int(*x).map(Value::I32),
            _ => None,
        })
    ),
    row!(
        "FloorToInt",
        "SystemSingle",
        "SystemInt32",
        Some(|a| match a {
            [Value::F32(x)] => ops::floor_to_int(*x).map(Value::I32),
            _ => None,
        })
    ),
    row!(
        "CeilToInt",
        "SystemSingle",
        "SystemInt32",
        Some(|a| match a {
            [Value::F32(x)] => ops::ceil_to_int(*x).map(Value::I32),
            _ => None,
        })
    ),
    row!("Abs", "SystemInt32", "SystemInt32", i1!(ops::abs_int)),
    row!(
        "Log",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::log_base)
    ),
    row!(
        "Pow",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::pow)
    ),
    row!(
        "Min",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::min_f)
    ),
    row!(
        "Max",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::max_f)
    ),
    row!(
        "Clamp",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::clamp_f)
    ),
    row!(
        "Clamp",
        "SystemInt32_SystemInt32_SystemInt32",
        "SystemInt32",
        i3!(ops::clamp_i)
    ),
    row!("Clamp01", "SystemSingle", "SystemSingle", f1!(ops::clamp01)),
    row!("Sign", "SystemSingle", "SystemSingle", f1!(ops::sign)),
    row!(
        "InverseLerp",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::inverse_lerp)
    ),
    row!(
        "SmoothStep",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        None
    ),
    row!(
        "MoveTowards",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::move_towards)
    ),
    row!(
        "Repeat",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::repeat)
    ),
    row!(
        "PingPong",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::ping_pong)
    ),
    row!(
        "DeltaAngle",
        "SystemSingle_SystemSingle",
        "SystemSingle",
        f2!(ops::delta_angle)
    ),
    row!(
        "LerpAngle",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::lerp_angle)
    ),
    row!(
        "MoveTowardsAngle",
        "SystemSingle_SystemSingle_SystemSingle",
        "SystemSingle",
        f3!(ops::move_towards_angle)
    ),
    row!(
        "IsPowerOfTwo",
        "SystemInt32",
        "SystemBoolean",
        Some(|a| match a {
            [Value::I32(x)] => ops::is_power_of_two(*x).map(Value::Bool),
            _ => None,
        })
    ),
    row!(
        "NextPowerOfTwo",
        "SystemInt32",
        "SystemInt32",
        i1!(ops::next_power_of_two)
    ),
    row!(
        "ClosestPowerOfTwo",
        "SystemInt32",
        "SystemInt32",
        i1!(ops::closest_power_of_two)
    ),
    row!("GammaToLinearSpace", "SystemSingle", "SystemSingle", None),
    row!("LinearToGammaSpace", "SystemSingle", "SystemSingle", None),
];
