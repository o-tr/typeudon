//! Compile-time folding of extern calls from textbook mathematics.
//!
//! Each registered extern is declared beside the function that evaluates it ([`Row`]). A row
//! without an evaluator is left as a call. `fold` returns `None` for every call that must stay a
//! call: an unknown signature, a row without an evaluator, or operands its evaluator declines. Values come from IEEE-754 arithmetic and the in-tree
//! kernels in `mathf::kernels`; no host `libm` is involved, so a folded value does not depend
//! on the machine that built the compiler.

mod bindings;
mod bounds;
mod color;
mod mathf;
mod quaternion;
mod vector;

pub use bindings::RowBindings;
pub use mathf::ROWS as MATHF_ROWS;

/// A scalar the folder can read or produce. The fold engine's own value type replaces this when
/// it lands; the rows only ever see scalars.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    F32(f32),
    I32(i32),
    Bool(bool),
    Vec2([f32; 2]),
    Vec3([f32; 3]),
    Vec4([f32; 4]),
    /// `(x, y, z, w)`.
    Quat([f32; 4]),
    /// `(r, g, b, a)`.
    Color([f32; 4]),
    /// `(center.xyz, size.xyz)`.
    Bounds([f32; 6]),
}

/// An evaluator: `None` when the call must stay a call.
pub type Fold = fn(&[Value]) -> Option<Value>;

/// One extern: its Udon signature and the evaluator. `fold` is `None` for a member that is never
/// folded, which is registered so that every declared member has an explicit disposition.
pub struct Row {
    pub signature: &'static str,
    /// Runtime effect contract; independent of the availability of a fold evaluator.
    pub purity: typeudon_fold_vm::Purity,
    pub fold: Option<Fold>,
    pub operands: Operands,
}

/// How a row's operand list relates to the parameters its signature lists, which omit the
/// receiver of an instance member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operands {
    /// There is no receiver operand: the operands are the parameters listed by the signature.
    Listed,
    /// The receiver precedes the parameters listed by the signature.
    ReceiverAndListed,
}

/// Every row of every family.
pub fn rows() -> impl Iterator<Item = &'static Row> {
    [
        MATHF_ROWS,
        vector::VECTOR2_ROWS,
        vector::VECTOR3_ROWS,
        vector::VECTOR4_ROWS,
        quaternion::ROWS,
        color::ROWS,
        bounds::ROWS,
    ]
    .into_iter()
    .flatten()
}

pub fn lookup(signature: &str) -> Option<&'static Row> {
    rows().find(|row| row.signature == signature)
}

/// The value of `signature(args)`, or `None` when the call must stay a call.
pub fn fold(signature: &str, args: &[Value]) -> Option<Value> {
    (lookup(signature)?.fold?)(args)
}
