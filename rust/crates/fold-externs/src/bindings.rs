//! The rows as an extern host for the fold VM. A row is a function of its operand values, so it
//! runs as a [`Run::Compute`] and needs no handler over the heap.
use crate::{Operands, Row, Value, rows};
use std::rc::Rc;
use typeudon_fold_core::Value as VmValue;
use typeudon_fold_core::value::{
    Bounds as VmBounds, Color as VmColor, Quaternion as VmQuaternion, Vector2 as VmVector2,
    Vector3 as VmVector3, Vector4 as VmVector4,
};
use typeudon_fold_vm::abi::ExternAbi;
use typeudon_fold_vm::{Binding, Bindings, Exactness, Run};

/// The rows of every family as foldable externs.
///
/// A signature lists the parameters of a member but not the receiver of an instance member.
/// Each row independently declares whether its operands start with that receiver. Binding never
/// evaluates operand values: domain refusal belongs only to the resulting compute function.
pub struct RowBindings;

impl Bindings for RowBindings {
    fn bind(&self, signature: &str) -> Option<Binding> {
        bind_row(rows().find(|row| row.signature == signature)?)
    }
}

fn bind_row(row: &Row) -> Option<Binding> {
    let Row {
        signature,
        fold,
        purity,
        operands,
    } = row;
    let fold = (*fold)?;
    let listed = parameter_count(signature)?;
    let arguments = match operands {
        Operands::Listed => listed,
        Operands::ReceiverAndListed => listed.checked_add(1)?,
    };
    Some(Binding {
        purity: *purity,
        foldable: true,
        exact_when: Exactness::Never,
        run_local: false,
        run: Run::Compute {
            arguments,
            compute: Rc::new(move |operands| {
                let operands = operands.iter().map(from_vm).collect::<Option<Vec<_>>>()?;
                to_vm(fold(&operands)?)
            }),
        },
    })
}

/// The listed parameter count, using the fold VM's shared Udon ABI grammar.
fn parameter_count(signature: &str) -> Option<usize> {
    Some(ExternAbi::parse(signature)?.parameters().count())
}

fn from_vm(value: &VmValue) -> Option<Value> {
    Some(match value {
        VmValue::F32(x) => Value::F32(*x),
        VmValue::I32(x) => Value::I32(*x),
        VmValue::Bool(x) => Value::Bool(*x),
        VmValue::Vector2(v) => Value::Vec2([v.x, v.y]),
        VmValue::Vector3(v) => Value::Vec3([v.x, v.y, v.z]),
        VmValue::Vector4(v) => Value::Vec4([v.x, v.y, v.z, v.w]),
        VmValue::Quaternion(q) => Value::Quat([q.x, q.y, q.z, q.w]),
        VmValue::Color(c) => Value::Color([c.r, c.g, c.b, c.a]),
        // The rows keep the size, the VM keeps half of it; doubling and halving are exact.
        VmValue::Bounds(b) => Value::Bounds([
            b.center.x,
            b.center.y,
            b.center.z,
            b.extents.x * 2.0,
            b.extents.y * 2.0,
            b.extents.z * 2.0,
        ]),
        _ => return None,
    })
}

fn to_vm(value: Value) -> Option<VmValue> {
    Some(match value {
        Value::F32(x) => VmValue::F32(x),
        Value::I32(x) => VmValue::I32(x),
        Value::Bool(x) => VmValue::Bool(x),
        Value::Vec2([x, y]) => VmValue::Vector2(VmVector2 { x, y }),
        Value::Vec3([x, y, z]) => VmValue::Vector3(VmVector3 { x, y, z }),
        Value::Vec4([x, y, z, w]) => VmValue::Vector4(VmVector4 { x, y, z, w }),
        Value::Quat([x, y, z, w]) => VmValue::Quaternion(VmQuaternion { x, y, z, w }),
        Value::Color([r, g, b, a]) => VmValue::Color(VmColor { r, g, b, a }),
        Value::Bounds([cx, cy, cz, sx, sy, sz]) => VmValue::Bounds(VmBounds {
            center: VmVector3 {
                x: cx,
                y: cy,
                z: cz,
            },
            extents: VmVector3 {
                x: sx * 0.5,
                y: sy * 0.5,
                z: sz * 0.5,
            },
        }),
    })
}
