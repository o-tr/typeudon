//! Which indexed accesses stay inside their array, as the range solve proves them.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::HashSet;

#[derive(Default)]
pub struct Analysis {
    accesses: HashSet<(ExprId, ExprId)>,
}
impl Analysis {
    pub fn contains(&self, array: ExprId, index: ExprId) -> bool {
        self.accesses.contains(&(array, index))
    }
}
pub fn analyze(program: &Program, ranges: &super::integer_ranges::Analysis) -> Analysis {
    let mut analysis = Analysis::default();
    // A guard `i < R.length` leaves `i - R.length <= -1` in the range solve, which a push onto `R`
    // keeps and a shortening drops. Code the solve found dead has no access to bound.
    struct Domain<'a> {
        ranges: &'a super::integer_ranges::Analysis,
        accesses: &'a mut HashSet<(ExprId, ExprId)>,
        dead: bool,
    }
    impl Domain<'_> {
        fn access(&mut self, array: &Expr, index: &Expr) {
            if self.dead || self.ranges.inside(array.id, index.id) {
                self.accesses.insert((array.id, index.id));
            }
        }
    }
    impl Visit for Domain<'_> {
        fn stmt(&mut self, statement: &Stmt) {
            let outer = self.dead;
            self.dead |= self.ranges.unreachable(statement.id);
            visit::walk_stmt(self, statement);
            self.dead = outer;
        }
        fn expr(&mut self, expression: &Expr) {
            if let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expression.kind
            {
                self.access(array, index);
            }
            visit::walk_expr(self, expression);
        }
        fn place(&mut self, place: &Place) {
            if let Place::Index { array, index } = place {
                self.access(array, index);
            }
            visit::walk_place(self, place);
        }
    }
    visit::program(
        &mut Domain {
            ranges,
            accesses: &mut analysis.accesses,
            dead: false,
        },
        program,
    );
    analysis
}
