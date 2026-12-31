//! `UnityEngine.Quaternion`. Rotation-valued results are unique only up to sign; the convention
//! is fixed by each row's formula (no sign change). Members built on trigonometry (`Euler`, `Angle`,
//! `FromToRotation`), `LookRotation` (the documentation does not fix which of the two signs it
//! returns) and members whose pages are
//! unconfirmed or whose tolerance is unspecified (equality) are never folded.

mod ops;

use crate::{Operands, Row, Value};

macro_rules! row {
    ($operands:ident, $sig:expr, $fold:expr) => {
        Row {
            signature: $sig,
            purity: typeudon_fold_vm::Purity::Pure,
            fold: $fold,
            operands: Operands::$operands,
        }
    };
}

fn finite_lanes(q: [f32; 4]) -> Option<Value> {
    q.iter().all(|c| c.is_finite()).then_some(Value::Quat(q))
}

fn lane(a: &[Value], i: usize) -> Option<Value> {
    match a {
        [Value::Quat(q)] => q[i].is_finite().then_some(Value::F32(q[i])),
        _ => None,
    }
}

pub static ROWS: &[Row] = &[
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__Equals__SystemObject__SystemBoolean",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__ctor__SystemSingle_SystemSingle_SystemSingle_SystemSingle__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::F32(x), Value::F32(y), Value::F32(z), Value::F32(w)] =>
                finite_lanes([*x, *y, *z, *w]),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__get_identity__UnityEngineQuaternion",
        Some(|_| Some(Value::Quat([0.0, 0.0, 0.0, 1.0])))
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__get_x__SystemSingle",
        Some(|a| lane(a, 0))
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__get_y__SystemSingle",
        Some(|a| lane(a, 1))
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__get_z__SystemSingle",
        Some(|a| lane(a, 2))
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__get_w__SystemSingle",
        Some(|a| lane(a, 3))
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Dot__UnityEngineQuaternion_UnityEngineQuaternion__SystemSingle",
        Some(|a| match a {
            [Value::Quat(x), Value::Quat(y)] => crate::vector::ops::dot(*x, *y).map(Value::F32),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__op_Multiply__UnityEngineQuaternion_UnityEngineQuaternion__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(x), Value::Quat(y)] => ops::multiply(*x, *y).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__op_Multiply__UnityEngineQuaternion_UnityEngineVector3__UnityEngineVector3",
        Some(|a| match a {
            [Value::Quat(q), Value::Vec3(v)] => ops::rotate(*q, *v).map(Value::Vec3),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Inverse__UnityEngineQuaternion__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(q)] => ops::inverse(*q).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__get_normalized__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(q)] => ops::normalized(*q).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Normalize__UnityEngineQuaternion__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(q)] => ops::normalized(*q).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Lerp__UnityEngineQuaternion_UnityEngineQuaternion_SystemSingle__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(x), Value::Quat(y), Value::F32(t)] =>
                ops::lerp(*x, *y, *t).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__LerpUnclamped__UnityEngineQuaternion_UnityEngineQuaternion_SystemSingle__UnityEngineQuaternion",
        Some(|a| match a {
            [Value::Quat(x), Value::Quat(y), Value::F32(t)] =>
                ops::lerp_unclamped(*x, *y, *t).map(Value::Quat),
            _ => None,
        })
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__LookRotation__UnityEngineVector3_UnityEngineVector3__UnityEngineQuaternion",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__LookRotation__UnityEngineVector3__UnityEngineQuaternion",
        None
    ),
    // Never folded: trigonometric constructions stay calls; the other pages are unconfirmed.
    row!(
        Listed,
        "UnityEngineQuaternion.__Euler__SystemSingle_SystemSingle_SystemSingle__UnityEngineQuaternion",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Euler__UnityEngineVector3__UnityEngineQuaternion",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__Angle__UnityEngineQuaternion_UnityEngineQuaternion__SystemSingle",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__FromToRotation__UnityEngineVector3_UnityEngineVector3__UnityEngineQuaternion",
        None
    ),
    row!(
        ReceiverAndListed,
        "UnityEngineQuaternion.__Equals__UnityEngineQuaternion__SystemBoolean",
        None
    ),
    row!(
        Listed,
        "UnityEngineQuaternion.__op_Equality__UnityEngineQuaternion_UnityEngineQuaternion__SystemBoolean",
        None
    ),
];
