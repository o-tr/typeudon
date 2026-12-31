//! Runtime kind receipts for actual local read sources demanded by checked stores.
use super::{DeclaredKinds, Kinds};
use crate::hir::{
    flow::{Index, LocalValues, UnitKind},
    visit::{self, Visit},
    *,
};

/// The shared structured source proof selects the value at the actual read.
/// Why not from a local's type: the stale narrowing is the fact being judged.
pub(super) fn collect(kinds: &mut DeclaredKinds, program: &Program, index: &Index<'_>) {
    if program.literals.call_stores.is_empty() {
        return;
    }
    let values = LocalValues::new(index);
    let mut pending = Vec::new();
    let mut demand = StoreDemand {
        stores: &program.literals.call_stores,
        inputs: Inputs {
            values: &values,
            pending: &mut pending,
        },
    };
    visit::program(&mut demand, program);

    let mut domains = HashMap::default();
    resolve(
        kinds,
        &values,
        pending,
        &mut domains,
        &mut HashSet::default(),
    );
    kinds.locals.extend(domains);
}

/// Actual source domains may also be demanded by a consumer of a selected
/// read. Both stores and reads follow the same local source equation and the
/// same kind classifier; no separate expression-kind rule at the consumer.
pub(crate) struct ActualValues<'a, 'i, 'p> {
    kinds: &'a DeclaredKinds,
    values: &'a LocalValues<'i, 'p>,
    domains: HashMap<ExprId, (Kinds, Kinds)>,
    visited: HashSet<ExprId>,
    evaluated: HashMap<ExprId, Kinds>,
}

impl<'a, 'i, 'p> ActualValues<'a, 'i, 'p> {
    pub(in crate::effects) fn new(
        kinds: &'a DeclaredKinds,
        values: &'a LocalValues<'i, 'p>,
    ) -> Self {
        Self {
            kinds,
            values,
            domains: HashMap::default(),
            visited: HashSet::default(),
            evaluated: HashMap::default(),
        }
    }

    pub(crate) fn domain(&mut self, value: &Expr) -> Kinds {
        if let Some(&domain) = self.evaluated.get(&value.id) {
            return domain;
        }
        let mut pending = Vec::new();
        Inputs {
            values: self.values,
            pending: &mut pending,
        }
        .expr(value);
        resolve(
            self.kinds,
            self.values,
            pending,
            &mut self.domains,
            &mut self.visited,
        );
        let domain = self.kinds.kinds_at(value, true, Some(&self.domains));
        self.evaluated.insert(value.id, domain);
        domain
    }
}

// Resolve each actual read once, after the local reads of its selected
// value. Cycles and unselected sources remain unknown.
fn resolve<'p>(
    kinds: &DeclaredKinds,
    values: &LocalValues<'_, 'p>,
    mut pending: Vec<(ExprId, &'p Expr, bool)>,
    domains: &mut HashMap<ExprId, (Kinds, Kinds)>,
    visited: &mut HashSet<ExprId>,
) {
    while let Some((read, source, ready)) = pending.pop() {
        if ready {
            let plain = kinds.kinds_at(source, false, Some(domains));
            let literal = kinds.kinds_at(source, true, Some(domains));
            domains.insert(read, (plain, literal));
        } else if visited.insert(read) {
            pending.push((read, source, true));
            Inputs {
                values,
                pending: &mut pending,
            }
            .expr(source);
        }
    }
}

struct Inputs<'a, 'i, 'p> {
    values: &'a LocalValues<'i, 'p>,
    pending: &'a mut Vec<(ExprId, &'p Expr, bool)>,
}

impl Inputs<'_, '_, '_> {
    fn local(&mut self, read: &Expr) {
        if read.direct_local().is_none() {
            return;
        }
        let index = self.values.index();
        let Some(unit) = index.expr_unit(read.id) else {
            return;
        };
        let UnitKind::Function(function) = index.unit(unit).kind else {
            return;
        };
        if let Some(source) = self.values.at_read(function, read) {
            self.pending.push((read.id, source, false));
        }
    }
}

impl Visit for Inputs<'_, '_, '_> {
    fn expr(&mut self, expr: &Expr) {
        self.local(expr);
        visit::walk_expr(self, expr);
    }
}

struct StoreDemand<'a, 'i, 'p> {
    stores: &'a HashSet<ExprId>,
    inputs: Inputs<'a, 'i, 'p>,
}

impl Visit for StoreDemand<'_, '_, '_> {
    fn expr(&mut self, expr: &Expr) {
        if self.stores.contains(&expr.id)
            && let Some(call) = actions::project_invocation(expr)
        {
            for argument in call.arguments {
                self.inputs.local(argument);
            }
        }
        visit::walk_expr(self, expr);
    }
}
