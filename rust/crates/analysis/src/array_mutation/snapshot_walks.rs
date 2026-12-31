//! Closed snapshot-length walks. A shrink elsewhere in a program does not
//! invalidate a length captured immediately before a synchronous walk. This
//! proof concerns only the lifetime of that length, not density or presence.
use super::Analysis;
use crate::hir::{
    flow::{self, CounterWrites, Index, Repeated, Span},
    visit::{self, Visit},
    *,
};
use typeudon_hir::{HashMap, HashSet};

struct Scan<'a, 'p> {
    index: &'a Index<'p>,
    effects: &'a Analysis,
    function: FunctionId,
    reads: HashSet<ExprId>,
    repeated_exprs: HashSet<ExprId>,
    repeated_stmts: HashSet<StmtId>,
}

impl Scan<'_, '_> {
    fn safe(&self, statement: &Stmt) -> bool {
        let span = self.index.stmt_span(statement.id);
        !span.is_unknown()
            && !self.repeated_stmts.contains(&statement.id)
            && !self.index.waits_in(span)
            && self.effects.statement_shrink_free(statement)
    }

    fn sequence(&mut self, statements: &[Stmt]) {
        // Both captures must be established in this very sequence, not merely
        // textually earlier in another branch. Record each declaration once.
        let mut declarations = HashMap::default();
        for (at, statement) in statements.iter().enumerate() {
            for item in statement.direct_declarations() {
                declarations.insert(item.binding.id, (at, &item.initializer));
            }
            let Some((initializers, test, update)) = statement.direct_counted_for_header() else {
                continue;
            };
            let Some((left, right)) = test.binary_operands(BinaryOperator::LessThan) else {
                continue;
            };
            let [first] = initializers else {
                continue;
            };
            let counter = first.binding.id;
            if left.direct_local() != Some(counter)
                || !matches!(first.initializer.direct_literal(), Some(Literal::Number(n)) if *n == 0.0)
                || flow::local_increment(update).map(|(binding, _)| binding) != Some(counter)
                || self
                    .index
                    .events()
                    .counter_writes(statement.id, counter, Some(update.id))
                    != CounterWrites::StepOnly
                || [test.id, first.initializer.id, update.id]
                    .iter()
                    .any(|id| self.repeated_exprs.contains(id))
            {
                continue;
            }
            let Some(length) = right.direct_local() else {
                continue;
            };
            let Some((start, snapshot)) = declarations.remove(&length) else {
                continue;
            };
            let Some((target, Some(array))) = snapshot.direct_field_get() else {
                continue;
            };
            if target != FieldTarget::ArrayLength {
                continue;
            }
            let Some(source) = array.direct_local() else {
                continue;
            };
            let Some((captured, initializer)) = declarations.get(&source) else {
                continue;
            };
            // The same local names the same receiver throughout the interval.
            // The index authenticates unique storage, the ordinary unit, and
            // absence of any rebind/capture; the effect authority certifies
            // every statement from the snapshot through the complete loop.
            if *captured >= start
                || self
                    .index
                    .sole_local_initialization(source, initializer.id, self.function)
                    .is_none()
                || self
                    .index
                    .sole_local_initialization(length, snapshot.id, self.function)
                    .is_none()
                || !statements[start..=at].iter().all(|stmt| self.safe(stmt))
            {
                continue;
            }
            let loop_span = self.index.stmt_span(statement.id);
            self.reads.extend(
                self.index
                    .mentions(source)
                    .reads
                    .iter()
                    .map(|read| read.expr)
                    .filter(|id| {
                        !self.repeated_exprs.contains(id)
                            && within(loop_span, self.index.expr_span(*id))
                    }),
            );
        }
    }
}

fn within(outer: Span, inner: Span) -> bool {
    !outer.is_unknown() && !inner.is_unknown() && outer.encloses(inner)
}

impl Visit for Scan<'_, '_> {
    fn stmt(&mut self, statement: &Stmt) {
        visit::for_each_direct_sequence(statement, |sequence| self.sequence(sequence));
        visit::walk_stmt(self, statement);
    }
}

pub(super) fn kept_reads(index: &Index<'_>, effects: &Analysis) -> HashSet<ExprId> {
    let mut scan = Scan {
        index,
        effects,
        function: FunctionId(0),
        reads: HashSet::default(),
        repeated_exprs: index
            .repeated()
            .iter()
            .filter_map(|repeat| match *repeat {
                Repeated::Expr(id) => Some(id),
                _ => None,
            })
            .collect(),
        repeated_stmts: index
            .repeated()
            .iter()
            .filter_map(|repeat| match *repeat {
                Repeated::Stmt(id) => Some(id),
                _ => None,
            })
            .collect(),
    };
    for function in index.program().functions.values() {
        // A sliced callee may be resumed in a different event; no interval
        // proof is published for it, even when the local body has no await.
        if index.callee_waits(function.id) {
            continue;
        }
        scan.function = function.id;
        scan.sequence(&function.body.statements);
        visit::function(&mut scan, function);
    }
    scan.reads
}
