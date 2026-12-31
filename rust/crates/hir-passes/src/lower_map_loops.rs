//! A live Map iterator may become a snapshot only while no reachable operation can change any Map.
//! This deliberately avoids alias-sensitive effect claims.
//!
//! A body that sets, deletes or clears keeps the live iterator: the backend walks the key list as it
//! changes and moves the loop position when the body removes an entry, as in ECMAScript. A loop
//! whose callees can remove an entry, or whose body awaits and so lets other jobs and events run,
//! is marked, so that the backend keeps its position where they can move it. A body whose effects
//! no analysis can follow (a native call or a promise handler) is refused, because the loop
//! position could not follow them. What a body and its callees do is asked of `effects`, which
//! lives above this crate.
use anyhow::Result;
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// What running a piece of code may do to a live Map or Set iterator.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct MapChanges {
    /// `set` or `add`, here or in a callee: appends keys or updates a value.
    pub sets: bool,
    /// `delete` or `clear`, here or in a callee.
    pub removes: bool,
    /// The part of `removes` that a callee does.
    pub callee_removes: bool,
    /// Code no walk can follow.
    pub opaque: bool,
    /// An `await` of this code itself: anything else the program does can run before the next
    /// statement.
    pub suspends: bool,
}
impl MapChanges {
    /// Adds what a callee with the changes `other` does. Why not its `suspends`: a callee's
    /// `await` does not suspend the caller.
    pub fn union(&mut self, other: Self) {
        self.sets |= other.sets;
        self.removes |= other.removes;
        self.callee_removes |= other.callee_removes;
        self.opaque |= other.opaque;
    }
}

/// Whether the program has a loop `lower` decides on, so that the caller only then pays for the
/// analysis that answers it.
pub fn applies(program: &Program) -> bool {
    struct Loops(bool);
    impl Visit for Loops {
        fn stmt(&mut self, stmt: &Stmt) {
            self.0 |= matches!(&stmt.kind, StmtKind::ForOf { iterable, .. } if matches!(
                iterable.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::MapLoop(..)),
                    ..
                }
            ));
            visit::walk_stmt(self, stmt);
        }
    }
    let mut loops = Loops(false);
    visit::program(&mut loops, program);
    loops.0
}

/// Rewrites every `for of` over `Map.values()`, wherever its statement sits: a Promise handler's
/// block is reachable only through an expression, so a walk over statements alone would leave a
/// loop there unlowered for the backend. `changes` answers for a loop body and all it calls.
pub fn lower(program: &mut Program, changes: &dyn Fn(&Stmt) -> MapChanges) -> Result<()> {
    let mut lowering = Lowering {
        changes,
        error: None,
    };
    visit_mut::program(&mut lowering, program);
    lowering.error.map_or(Ok(()), Err)
}

struct Lowering<'a> {
    changes: &'a dyn Fn(&Stmt) -> MapChanges,
    error: Option<anyhow::Error>,
}
impl VisitMut for Lowering<'_> {
    fn stmt(&mut self, statement: &mut Stmt) {
        if self.error.is_some() {
            return;
        }
        if let StmtKind::ForOf { iterable, body, .. } = &mut statement.kind
            && let ExprKind::Call {
                target: CallTarget::Host(host @ HostCall::MapLoop(..)),
                ..
            } = &mut iterable.kind
        {
            let changes = (self.changes)(body);
            if changes.opaque {
                self.error = Some(
                    typeudon_hir::Unsupported {
                        shapes: Vec::new(),
                        ask: None,
                        reason: "Map and Set iteration requires a body without native calls or promise handlers"
                            .to_owned(),
                        origin: statement.origin,
                    }
                    .into(),
                );
                return;
            }
            if let HostCall::MapLoop(_, _, walk) = host {
                // Only a removal through a callee or across an `await`: the body's own `delete`
                // and `clear` are moved where they are emitted.
                *walk = if changes.suspends {
                    MapWalk::Suspended
                } else if changes.callee_removes {
                    MapWalk::Callee
                } else {
                    MapWalk::Local
                };
            }
            // A body that sets, deletes or clears keeps the iterator live: the backend walks the key
            // list as it changes and moves its position when the body removes an entry. Any other
            // body cannot change a map, so a snapshot is the same sequence.
            if !changes.suspends && !changes.sets && !changes.removes {
                let HostCall::MapLoop(kind, projection, _) = *host else {
                    unreachable!()
                };
                *host = HostCall::MapToArray(kind, projection);
            }
        }
        visit_mut::walk_stmt(self, statement);
    }
}
