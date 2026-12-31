use crate::{
    BindingId, CallTarget, Expr, ExprId, ExprKind, HostCall, Origin, Stmt, StmtId, StmtKind,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElementProof {
    NeverLacking,
    Dense,
    HoleFree,
    NoStoredUndefined,
    NoUndefinedStoredHere,
    UniformUnset,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexPresence {
    /// The consumer handles absence or has its own bounds and initialization
    /// invariant. This says nothing about the presence of a reference payload.
    BoundaryChecked,
    /// The captured receiver has to meet the proof even for zero reads. `NeverLacking` can hold at
    /// one program point only, so each read asks for it again.
    NeedsProof(ElementProof),
}

/// A store has no read obligation. Converting a place into a value must choose one.
///
/// ```compile_fail
/// use typeudon_hir::{Expr, ExprKind, IndexRead};
/// fn raw(array: Box<Expr>, index: Box<Expr>) -> ExprKind {
///     ExprKind::Index(IndexRead { array, index })
/// }
/// ```
#[derive(Clone, Debug)]
pub struct IndexRead {
    pub array: Box<Expr>,
    pub index: Box<Expr>,
    presence: IndexPresence,
}

impl IndexRead {
    pub fn presence(&self) -> IndexPresence {
        self.presence
    }

    pub fn rewrite(&self, array: Expr, index: Expr) -> ExprKind {
        Self::new_kind(array, index, self.presence)
    }

    fn new_kind(array: Expr, index: Expr, presence: IndexPresence) -> ExprKind {
        ExprKind::Index(Self {
            array: Box::new(array),
            index: Box::new(index),
            presence,
        })
    }
}

impl ExprKind {
    pub fn boundary_checked_index(array: Expr, index: Expr) -> Self {
        IndexRead::new_kind(array, index, IndexPresence::BoundaryChecked)
    }
}

/// Copies of a captured source share its requirement. Requiring it only when indexing would
/// miss empty walks.
#[derive(Clone, Copy)]
pub struct CapturedElements {
    binding: BindingId,
    presence: IndexPresence,
}

impl CapturedElements {
    pub fn capture(
        binding: BindingId,
        presence: IndexPresence,
        checks: &mut Vec<Stmt>,
        origin: Origin,
        ids: impl FnOnce() -> (ExprId, ExprId, StmtId),
    ) -> Self {
        if let IndexPresence::NeedsProof(proof) = presence {
            let requirement = match proof {
                ElementProof::NeverLacking => HostCall::ArrayRequireNeverLacking,
                ElementProof::Dense => HostCall::ArrayRequireDense,
                ElementProof::HoleFree => HostCall::ArrayRequireHoleFree,
                ElementProof::NoStoredUndefined => HostCall::ArrayRequireNoStoredUndefined,
                ElementProof::NoUndefinedStoredHere => HostCall::ArrayRequireNoUndefinedStoredHere,
                ElementProof::UniformUnset => HostCall::ArrayRequireUniformUnset,
            };
            let (local, call, id) = ids();
            let receiver = Expr {
                id: local,
                origin,
                kind: ExprKind::Local(binding),
            };
            let required = Expr {
                id: call,
                origin,
                kind: ExprKind::Call {
                    target: CallTarget::Host(requirement),
                    receiver: Some(Box::new(receiver)),
                    arguments: Vec::new(),
                },
            };
            checks.push(Stmt {
                id,
                origin,
                kind: StmtKind::Eval(required),
            });
        }
        Self { binding, presence }
    }

    pub fn boundary_checked(binding: BindingId) -> Self {
        Self {
            binding,
            presence: IndexPresence::BoundaryChecked,
        }
    }

    pub fn at(self, id: ExprId, origin: Origin, index: Expr) -> ExprKind {
        let array = Expr {
            id,
            origin,
            kind: ExprKind::Local(self.binding),
        };
        IndexRead::new_kind(array, index, self.presence)
    }
}
