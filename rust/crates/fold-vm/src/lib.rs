//! The VM of the compile-time fold engine: the machine and its program model, the managed
//! heap execution against an extern host, the loader of emitted UASM, the extern registry
//! with its declaration table, the bridge between the two and the execution of a loaded program.
//!
//! The backend's `start_fold.rs` runs it.

pub mod abi;
mod affine_loop;
pub use affine_loop::{Kind as AffineKind, Op as AffineOp, Operation as AffineOperation};
pub mod bridge;
pub mod declared;
pub mod execution;
pub mod fold;
pub mod machine;
pub mod managed;
pub mod registry;
mod repeat;
pub mod uasm;

// The `declare!` macros expand to `$crate::` paths, so the items they name are re-exported at the root.
pub use declared::{
    ArrayElement, ArrayWrite, Cut, Declared, Fold, FrameProtocol, INVARIANT_CULTURE_EXTERN,
    PreparedProgram, Rebuilt, ReplayedCall, Write, evaluate_declared_at_cut,
};
pub use fold::{Barrier, Binding, Bindings, Compute, Exactness, ExternBarrier, Limits, Run, Stop};
pub use registry::{Declaration, DeclaredOptions, Purity, declarations, inventory};
pub use uasm::{Listing, Op, parse_listing};
