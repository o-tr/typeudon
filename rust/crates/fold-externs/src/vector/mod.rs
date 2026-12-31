//! `UnityEngine.Vector2`, `Vector3` and `Vector4`. A rows fold; B rows fold inside the documented
//! domain; C rows (equality, constructors with omitted lanes, whose pages could not
//! be confirmed) are registered and never fold. Members that write their receiver (`Set`,
//! `set_x`, in-place `Normalize`) belong to the fold engine's receiver model, not to a row.

pub(crate) mod ops;

use crate::{Operands, Row, Value};

fn finite_lane(x: f32) -> Option<Value> {
    x.is_finite().then_some(Value::F32(x))
}

macro_rules! sig {
    ($ty:literal, $name:literal, $params:expr, $ret:expr) => {
        concat!("UnityEngine", $ty, ".__", $name, "__", $params, "__", $ret)
    };
}

macro_rules! sig0 {
    ($ty:literal, $name:literal, $ret:expr) => {
        concat!("UnityEngine", $ty, ".__", $name, "__", $ret)
    };
}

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

/// One row set per vector type: `$vals` is the `Value` variant, `$n` the lane count, `$ty` the
/// type name as it appears in the extern name, and `$extra` the rows only this type has.
macro_rules! vector_type {
    ($rows:ident, $ty:literal, $vals:ident, $n:literal, [$($lane:literal => $getter:literal),*], [$($extra:expr),* $(,)?]) => {
        pub static $rows: &[Row] = &[
            row!(Listed, sig!($ty, "op_Addition", concat!("UnityEngine", $ty, "_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::add(*x, *y).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "op_Subtraction", concat!("UnityEngine", $ty, "_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::sub(*x, *y).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "op_UnaryNegation", concat!("UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x)] => ops::neg(*x).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "op_Multiply", concat!("UnityEngine", $ty, "_SystemSingle"), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::F32(s)] => ops::mul(*x, *s).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "op_Multiply", concat!("SystemSingle_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::F32(s), Value::$vals(x)] => ops::mul(*x, *s).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "op_Division", concat!("UnityEngine", $ty, "_SystemSingle"), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::F32(s)] => ops::div(*x, *s).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "Scale", concat!("UnityEngine", $ty, "_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::scale(*x, *y).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "Dot", concat!("UnityEngine", $ty, "_UnityEngine", $ty), "SystemSingle"),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::dot(*x, *y).map(Value::F32), _ => None })),
            row!(ReceiverAndListed, sig0!($ty, "get_sqrMagnitude", "SystemSingle"),
                Some(|a| match a { [Value::$vals(x)] => ops::sqr_magnitude(*x).map(Value::F32), _ => None })),
            row!(ReceiverAndListed, sig0!($ty, "get_magnitude", "SystemSingle"),
                Some(|a| match a { [Value::$vals(x)] => ops::magnitude(*x).map(Value::F32), _ => None })),
            row!(Listed, sig!($ty, "Distance", concat!("UnityEngine", $ty, "_UnityEngine", $ty), "SystemSingle"),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::distance(*x, *y).map(Value::F32), _ => None })),
            row!(Listed, sig!($ty, "Lerp", concat!("UnityEngine", $ty, "_UnityEngine", $ty, "_SystemSingle"), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y), Value::F32(t)] => ops::lerp(*x, *y, *t).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "LerpUnclamped", concat!("UnityEngine", $ty, "_UnityEngine", $ty, "_SystemSingle"), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y), Value::F32(t)] => ops::lerp_unclamped(*x, *y, *t).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "Min", concat!("UnityEngine", $ty, "_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::min(*x, *y).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "Max", concat!("UnityEngine", $ty, "_UnityEngine", $ty), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y)] => ops::max(*x, *y).map(Value::$vals), _ => None })),
            row!(ReceiverAndListed, sig!($ty, "get_Item", "SystemInt32", "SystemSingle"),
                Some(|a| match a { [Value::$vals(x), Value::I32(i)] => ops::item(*x, *i).map(Value::F32), _ => None })),
            row!(Listed, sig0!($ty, "get_zero", concat!("UnityEngine", $ty)),
                Some(|_| Some(Value::$vals([0.0; $n])))),
            row!(Listed, sig0!($ty, "get_one", concat!("UnityEngine", $ty)),
                Some(|_| Some(Value::$vals([1.0; $n])))),
            row!(Listed, sig0!($ty, "get_positiveInfinity", concat!("UnityEngine", $ty)),
                Some(|_| Some(Value::$vals([f32::INFINITY; $n])))),
            row!(Listed, sig0!($ty, "get_negativeInfinity", concat!("UnityEngine", $ty)),
                Some(|_| Some(Value::$vals([f32::NEG_INFINITY; $n])))),
            row!(ReceiverAndListed, sig0!($ty, "get_normalized", concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x)] => ops::normalized(*x).map(Value::$vals), _ => None })),
            row!(Listed, sig!($ty, "MoveTowards", concat!("UnityEngine", $ty, "_UnityEngine", $ty, "_SystemSingle"), concat!("UnityEngine", $ty)),
                Some(|a| match a { [Value::$vals(x), Value::$vals(y), Value::F32(d)] => ops::move_towards(*x, *y, *d).map(Value::$vals), _ => None })),
            // Never folded: no public page confirms them, or equality's tolerance is not specified.
            row!(Listed, sig!($ty, "op_Equality", concat!("UnityEngine", $ty, "_UnityEngine", $ty), "SystemBoolean"), None),
            row!(ReceiverAndListed, sig!($ty, "Equals", concat!("UnityEngine", $ty), "SystemBoolean"), None),
            row!(ReceiverAndListed, sig!($ty, "Equals", "SystemObject", "SystemBoolean"), None),
            $(row!(ReceiverAndListed, sig0!($ty, $getter, "SystemSingle"),
                Some(|a| match a { [Value::$vals(x)] => finite_lane(x[$lane]), _ => None })),)*
            $($extra),*
        ];
    };
}

macro_rules! normalize_static {
    ($ty:literal, $vals:ident) => {
        row!(
            Listed,
            sig!(
                $ty,
                "Normalize",
                concat!("UnityEngine", $ty),
                concat!("UnityEngine", $ty)
            ),
            Some(|a| match a {
                [Value::$vals(x)] => ops::normalized(*x).map(Value::$vals),
                _ => None,
            })
        )
    };
}

macro_rules! unary_float {
    ($ty:literal, $vals:ident, $name:literal, $f:path) => {
        row!(
            Listed,
            sig!(
                $ty,
                $name,
                concat!("UnityEngine", $ty, "_UnityEngine", $ty),
                concat!("UnityEngine", $ty)
            ),
            Some(|a| match a {
                [Value::$vals(x), Value::$vals(y)] => $f(*x, *y).map(Value::$vals),
                _ => None,
            })
        )
    };
}

macro_rules! angle_row {
    ($ty:literal, $vals:ident) => {
        row!(
            Listed,
            sig!(
                $ty,
                "Angle",
                concat!("UnityEngine", $ty, "_UnityEngine", $ty),
                "SystemSingle"
            ),
            Some(|a| match a {
                [Value::$vals(x), Value::$vals(y)] => ops::angle(*x, *y).map(Value::F32),
                _ => None,
            })
        )
    };
}

macro_rules! clamp_row {
    ($ty:literal, $vals:ident) => {
        row!(
            Listed,
            sig!(
                $ty,
                "ClampMagnitude",
                concat!("UnityEngine", $ty, "_SystemSingle"),
                concat!("UnityEngine", $ty)
            ),
            Some(|a| match a {
                [Value::$vals(x), Value::F32(m)] => ops::clamp_magnitude(*x, *m).map(Value::$vals),
                _ => None,
            })
        )
    };
}

vector_type!(VECTOR2_ROWS, "Vector2", Vec2, 2, [0 => "get_x", 1 => "get_y"], [
    row!(Listed, sig!("Vector2", "ctor", "SystemSingle_SystemSingle", "UnityEngineVector2"),
        Some(|a| match a { [Value::F32(x), Value::F32(y)] => ops::finite_lanes([*x, *y]).map(Value::Vec2), _ => None })),
    row!(Listed, sig0!("Vector2", "get_up", "UnityEngineVector2"), Some(|_| Some(Value::Vec2([0.0, 1.0])))),
    row!(Listed, sig0!("Vector2", "get_down", "UnityEngineVector2"), Some(|_| Some(Value::Vec2([0.0, -1.0])))),
    row!(Listed, sig0!("Vector2", "get_left", "UnityEngineVector2"), Some(|_| Some(Value::Vec2([-1.0, 0.0])))),
    row!(Listed, sig0!("Vector2", "get_right", "UnityEngineVector2"), Some(|_| Some(Value::Vec2([1.0, 0.0])))),
    row!(Listed, sig!("Vector2", "op_Multiply", "UnityEngineVector2_UnityEngineVector2", "UnityEngineVector2"),
        Some(|a| match a { [Value::Vec2(x), Value::Vec2(y)] => ops::scale(*x, *y).map(Value::Vec2), _ => None })),
    row!(Listed, sig!("Vector2", "op_Division", "UnityEngineVector2_UnityEngineVector2", "UnityEngineVector2"),
        Some(|a| match a { [Value::Vec2(x), Value::Vec2(y)] => ops::div_each(*x, *y).map(Value::Vec2), _ => None })),
    row!(Listed, sig!("Vector2", "Perpendicular", "UnityEngineVector2", "UnityEngineVector2"),
        Some(|a| match a { [Value::Vec2(x)] => ops::perpendicular(*x).map(Value::Vec2), _ => None })),
    unary_float!("Vector2", Vec2, "Reflect", ops::reflect),
    angle_row!("Vector2", Vec2),
    clamp_row!("Vector2", Vec2),
    row!(Listed, sig!("Vector2", "SignedAngle", "UnityEngineVector2_UnityEngineVector2", "SystemSingle"),
        Some(|a| match a { [Value::Vec2(x), Value::Vec2(y)] => ops::signed_angle2(*x, *y).map(Value::F32), _ => None })),
]);

vector_type!(VECTOR3_ROWS, "Vector3", Vec3, 3, [0 => "get_x", 1 => "get_y", 2 => "get_z"], [
    row!(Listed, sig!("Vector3", "op_Inequality", "UnityEngineVector3_UnityEngineVector3", "SystemBoolean"), None),
    row!(Listed, sig!("Vector3", "ctor", "SystemSingle_SystemSingle_SystemSingle", "UnityEngineVector3"),
        Some(|a| match a { [Value::F32(x), Value::F32(y), Value::F32(z)] => ops::finite_lanes([*x, *y, *z]).map(Value::Vec3), _ => None })),
    row!(Listed, sig!("Vector3", "ctor", "SystemSingle_SystemSingle", "UnityEngineVector3"), None),
    row!(Listed, sig0!("Vector3", "get_up", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([0.0, 1.0, 0.0])))),
    row!(Listed, sig0!("Vector3", "get_down", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([0.0, -1.0, 0.0])))),
    row!(Listed, sig0!("Vector3", "get_left", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([-1.0, 0.0, 0.0])))),
    row!(Listed, sig0!("Vector3", "get_right", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([1.0, 0.0, 0.0])))),
    row!(Listed, sig0!("Vector3", "get_forward", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([0.0, 0.0, 1.0])))),
    row!(Listed, sig0!("Vector3", "get_back", "UnityEngineVector3"), Some(|_| Some(Value::Vec3([0.0, 0.0, -1.0])))),
    row!(Listed, sig!("Vector3", "Cross", "UnityEngineVector3_UnityEngineVector3", "UnityEngineVector3"),
        Some(|a| match a { [Value::Vec3(x), Value::Vec3(y)] => ops::cross(*x, *y).map(Value::Vec3), _ => None })),
    unary_float!("Vector3", Vec3, "Reflect", ops::reflect),
    unary_float!("Vector3", Vec3, "Project", ops::project),
    unary_float!("Vector3", Vec3, "ProjectOnPlane", ops::project_on_plane),
    normalize_static!("Vector3", Vec3),
    angle_row!("Vector3", Vec3),
    clamp_row!("Vector3", Vec3),
    row!(Listed, sig!("Vector3", "SignedAngle", "UnityEngineVector3_UnityEngineVector3_UnityEngineVector3", "SystemSingle"),
        Some(|a| match a { [Value::Vec3(x), Value::Vec3(y), Value::Vec3(z)] => ops::signed_angle3(*x, *y, *z).map(Value::F32), _ => None })),
]);

vector_type!(VECTOR4_ROWS, "Vector4", Vec4, 4, [0 => "get_x", 1 => "get_y", 2 => "get_z", 3 => "get_w"], [
    row!(Listed, sig!("Vector4", "ctor", "SystemSingle_SystemSingle_SystemSingle_SystemSingle", "UnityEngineVector4"),
        Some(|a| match a { [Value::F32(x), Value::F32(y), Value::F32(z), Value::F32(w)] => ops::finite_lanes([*x, *y, *z, *w]).map(Value::Vec4), _ => None })),
    row!(Listed, sig!("Vector4", "ctor", "SystemSingle_SystemSingle_SystemSingle", "UnityEngineVector4"), None),
    row!(Listed, sig!("Vector4", "ctor", "SystemSingle_SystemSingle", "UnityEngineVector4"), None),
    unary_float!("Vector4", Vec4, "Project", ops::project),
    normalize_static!("Vector4", Vec4),
]);
