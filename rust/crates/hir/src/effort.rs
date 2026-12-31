//! How hard the range solve searches each loop.
use crate::visit::{self, Visit};
use crate::{Stmt, StmtKind};

/// How hard the search of each loop tries, an input of the solve that the walk memo replays
/// around: a walk that does not contain a loop whose effort changed is not taken again.
///
/// Why only the relation hypotheses are a dial: the proofs of the relations (`UpperQuery`) are
/// most of the cost of a search, and what they buy is array room and element presence, which
/// most loops have no reader for. The ranges of the locals stay, so a loop searched cheaply
/// still bounds its counters.
///
/// The default reserves general search for innermost loops because each
/// enclosing round repeats the inner proofs. Most questions about array room
/// and element presence arise in the loop that indexes the array.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Effort {
    /// Only innermost loops search all relations. Enclosing loops may check
    /// paired bounds on the difference between a counter and a private length.
    #[default]
    Innermost,
    /// Every loop searches its relations.
    Full,
}

impl Effort {
    /// Whether `searches_relations` reads `outer`; a caller that has to find it out can skip that.
    pub fn reads_nesting(self) -> bool {
        self == Self::Innermost
    }
    /// Whether a loop searches the full set of relations. The caller sets
    /// `outer` when the body contains another loop.
    pub fn searches_relations(self, outer: bool) -> bool {
        self == Self::Full || !outer
    }
}

/// Whether a loop is inside `stmt`.
pub fn contains_loop(stmt: &Stmt) -> bool {
    struct Find(bool);
    impl Visit for Find {
        fn stmt(&mut self, stmt: &Stmt) {
            if self.0 {
                return;
            }
            if matches!(
                stmt.kind,
                StmtKind::While { .. }
                    | StmtKind::DoWhile { .. }
                    | StmtKind::For { .. }
                    | StmtKind::ForOf { .. }
            ) {
                self.0 = true;
            } else {
                visit::walk_stmt(self, stmt);
            }
        }
    }
    let mut find = Find(false);
    // Why `stmt` and not `walk_stmt`: the body of a loop may itself be a loop.
    find.stmt(stmt);
    find.0
}
