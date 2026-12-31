//! The write footprints as the range solve reads them: the crate-wide footprint of a function or
//! of one node, plus the walk over a piece of a body that unites it with the stores of that piece.
use super::*;
use crate::effects;
use std::ops::Deref;

pub(super) use effects::{Effects, inert};

pub(super) struct Analysis(effects::Analysis, HashMap<ShapeId, FunctionId>);
impl Deref for Analysis {
    type Target = effects::Analysis;
    fn deref(&self) -> &effects::Analysis {
        &self.0
    }
}
impl Analysis {
    pub(super) fn new_with_unreached(
        index: &flow::Index<'_>,
        budget: &typeudon_hir::budget::CompilationBudget,
        unreached: &HashSet<BindingId>,
    ) -> Self {
        let program = index.program();
        Self(
            effects::Analysis::new_with_unreached(program, index, budget, unreached),
            program.objects.constructors.clone(),
        )
    }
    /// What evaluating `expr` itself may change (`effects::Analysis::node`). The walk drops the
    /// facts it reaches.
    pub(super) fn node(&self, expr: &Expr) -> Effects {
        self.0.node(expr)
    }
    /// The function `new` runs, where the program names it: a declared constructor, or the one of
    /// a ready object's shape.
    pub(super) fn constructed(&self, target: &NewTarget) -> Option<FunctionId> {
        match target {
            NewTarget::Constructor { function, .. } => Some(*function),
            NewTarget::Ready(shape) => self.1.get(shape).copied(),
            _ => None,
        }
    }
    /// Whether `new` only lays out the constants of a ready object: a shape that no constructor
    /// is named for runs no code of the program and writes nothing that exists.
    pub(super) fn lays_out_constants(&self, target: &NewTarget) -> bool {
        matches!(target, NewTarget::Ready(shape) if !self.1.contains_key(shape))
    }
    /// What running `visit` over a piece of a function body may write: the stores it makes, the
    /// footprint of each project function it calls, and everything for any other call.
    pub(super) fn of(&self, visit: impl FnOnce(&mut Collector<'_>)) -> Effects {
        let mut collector = Collector {
            analysis: self,
            effects: Effects::default(),
        };
        visit(&mut collector);
        collector.effects
    }
}

pub(super) struct Collector<'a> {
    analysis: &'a Analysis,
    effects: Effects,
}
impl Visit for Collector<'_> {
    fn expr(&mut self, expr: &Expr) {
        let function = match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => Some(*function),
            ExprKind::New { target, .. } => self.analysis.constructed(target),
            _ => None,
        };
        if matches!(&expr.kind, ExprKind::New { target, .. } if self.analysis.lays_out_constants(target))
        {
            visit::walk_expr(self, expr);
            return;
        }
        match function {
            Some(function) => match self.analysis.get(function) {
                Some(footprint) => self.effects.union(footprint),
                None => self.effects.unknown = true,
            },
            None => self.analysis.leaf(&mut self.effects, expr),
        }
        visit::walk_expr(self, expr);
    }
}
