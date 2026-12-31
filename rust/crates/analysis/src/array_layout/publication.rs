//! Which operands of a behaviour call hand over a fresh array that no other name has published yet.
use super::flow::{Collect, Location, Source};
use crate::hir::*;
use typeudon_hir::flow::{self, Index, UnitKind, WriteKind};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::{HashMap, HashSet, actions};

/// Follow only single-definition locals from this invocation. In particular
/// a parameter or field may already have been shared by an earlier entry.
fn fresh(
    index: &Index<'_>,
    facts: &Collect,
    unit: flow::UnitId,
    mut binding: BindingId,
) -> Option<ExprId> {
    let mut seen = HashSet::default();
    while seen.insert(binding) {
        let [write] = index.mentions(binding).writes.as_slice() else {
            return None;
        };
        if write.unit != unit || write.kind != WriteKind::Initialiser {
            return None;
        }
        match facts.initializers.get(&binding).map(Vec::as_slice) {
            Some([Source::Location(Location::Local(next))]) => binding = *next,
            Some([Source::Allocation(id)]) => {
                return (index.expr_unit(*id) == Some(unit) && facts.scalar_literals.contains(id))
                    .then_some(*id);
            }
            _ => return None,
        }
    }
    None
}

/// Outside code may synchronously call a different entry which publishes
/// an alias. Include those boundaries as well as explicit transports.
struct Boundaries<'a> {
    program: &'a Program,
    scopes: &'a call_graph::CallScopes<'a>,
    effects: HashSet<ExprId>,
    arguments: Vec<(ExprId, BindingId, Expr)>,
    initial: HashMap<BindingId, (ExprId, Option<BindingId>)>,
    literal_fields: HashMap<ExprId, Vec<(ExprId, Option<BindingId>)>>,
}
impl Visit for Boundaries<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        for declaration in stmt.direct_declarations() {
            if matches!(
                declaration.binding.declared.payload,
                Some(PayloadKind::Object(_) | PayloadKind::Array(_))
            ) {
                let init = &declaration.initializer;
                self.initial
                    .insert(declaration.binding.id, (init.id, init.direct_local()));
            }
        }
        visit::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &Expr) {
        // Collect only the helper operands. Effect classification below sees every node.
        match &expr.kind {
            ExprKind::Call {
                target, arguments, ..
            } => match target {
                CallTarget::Host(_) => {}
                CallTarget::Project { function, .. } => {
                    if self.program.behaviour_call_abis.contains_key(function)
                        && let Some(helper) = self.program.functions.get(function)
                    {
                        // Collect actual aggregate operands. Only the transfer
                        // owner decides which of them need an entry contract.
                        for (param, arg) in helper.parameters.iter().zip(arguments).skip(1) {
                            if matches!(
                                param.ty.payload,
                                Some(PayloadKind::Array(_) | PayloadKind::Object(_))
                            ) {
                                self.arguments.push((expr.id, param.binding, arg.clone()));
                            }
                        }
                    }
                }
            },
            ExprKind::Array { element, items } => {
                if element.is_reference()
                    && let Some(values) = items
                        .iter()
                        .map(|item| match item {
                            ArrayItem::Element(value) => Some((value.id, value.direct_local())),
                            ArrayItem::Guarded { .. } | ArrayItem::Spread(_) => None,
                        })
                        .collect::<Option<Vec<_>>>()
                {
                    self.literal_fields.insert(expr.id, values);
                }
            }
            ExprKind::Record { fields, .. } => {
                // Record exactly the checked operands of the literal. A
                // spread or presence expression has no such correspondence.
                if let Some(values) = fields
                    .iter()
                    .map(|item| match item {
                        RecordItem::Field(_, value) => Some((value.id, value.direct_local())),
                        RecordItem::Presence(..) | RecordItem::Spread { .. } => None,
                    })
                    .collect::<Option<Vec<_>>>()
                {
                    self.literal_fields.insert(expr.id, values);
                }
            }
            ExprKind::Index(_)
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Template { .. } => {}
        }
        let boundary = match actions::action_with(expr, &self.program.objects.constructors) {
            actions::Action::Enter(callee, _) => {
                self.scopes.closed_call(callee).is_none_or(|scope| {
                    scope
                        .iter()
                        .any(|id| self.program.behaviour_call_abis.contains_key(id))
                })
            }
            actions::Action::Write(place) => visit::place_leaves_call_graph(place),
            actions::Action::Nothing
            | actions::Action::Host(_)
            | actions::Action::Construct(_)
            | actions::Action::NativeRead(_)
            | actions::Action::Wait
            | actions::Action::Register
            | actions::Action::ReplaceCaught(_) => visit::expr_leaves_call_graph(expr),
        };
        if boundary {
            self.effects.insert(expr.id);
        }
        visit::walk_expr(self, expr);
    }
}

impl<'a> Boundaries<'a> {
    fn in_function(
        program: &'a Program,
        scopes: &'a call_graph::CallScopes<'a>,
        function: FunctionId,
    ) -> Self {
        let mut outside = Self {
            program,
            scopes,
            effects: HashSet::default(),
            arguments: Vec::new(),
            initial: HashMap::default(),
            literal_fields: HashMap::default(),
        };
        visit::function(&mut outside, &program.functions[&function]);
        outside
    }
}

/// One presence contract is emitted per helper input. Every incoming edge
/// must prove freshness and order, including the last evaluated operand.
pub(super) fn first_arguments(
    index: &Index<'_>,
    facts: &Collect,
    dense_literal: impl Fn(ExprId) -> bool,
    present: &mut HashSet<BindingId>,
) -> HashMap<BindingId, Vec<(ExprId, Expr)>> {
    let mut records = HashMap::default();
    let program = index.program();
    let scopes = call_graph::CallScopes::new(program);
    let mut inputs = HashMap::default();
    let mut rejected = HashSet::default();
    let functions: HashSet<_> = index
        .project_calls()
        .filter(|c| program.behaviour_call_abis.contains_key(&c.callee))
        .filter_map(|c| match index.unit(c.unit).kind {
            UnitKind::Function(f) => Some(f),
            _ => None,
        })
        .collect();
    for function in functions {
        let outside = Boundaries::in_function(program, &scopes, function);
        let calls = outside.arguments.iter().map(|s| s.0).collect();
        let early = flow::before_effects(index, function, &outside.effects, &calls);
        // The name can stand for its initializer only along a chain of
        // sole reads. No earlier field assignment, captured alias or peer
        // may then have replaced the child. A loop may revisit a single
        // read after publication, so also require the existing order proof.
        let literal = |call, mut id, mut local: Option<BindingId>| {
            while let Some(binding) = local {
                let &(init, next) = outside.initial.get(&binding)?;
                let [read] = index.mentions(binding).reads.as_slice() else {
                    return None;
                };
                if read.expr != id
                    || !early.contains(&call)
                    || index.sole_local_initialization(binding, init, function)
                        != index.expr_unit(call)
                    || index.expr_unit(call).is_none()
                {
                    return None;
                }
                (id, local) = (init, next);
            }
            Some(id)
        };
        // Every reached cell must be a fresh aggregate or a dense scalar
        // literal. Resolve aliases with the same publication and single-use
        // obligations at each level, including the leaf itself.
        let complete = |call, root| {
            let mut pending = vec![root];
            let mut seen = HashSet::default();
            while let Some(id) = pending.pop() {
                if !seen.insert(id) {
                    return false;
                }
                if dense_literal(id) {
                    continue;
                }
                let Some(fields) = outside.literal_fields.get(&id) else {
                    return false;
                };
                if fields.is_empty() && !facts.empty.contains(&id) {
                    return false;
                }
                for &(field, local) in fields {
                    let Some(child) = literal(call, field, local) else {
                        return false;
                    };
                    pending.push(child);
                }
            }
            true
        };
        for (call, binding, arg) in outside.arguments {
            if let Some(parent) = literal(call, arg.id, arg.direct_local())
                && outside.literal_fields.contains_key(&parent)
                && complete(call, parent)
            {
                *records.entry(binding).or_insert(0usize) += 1;
            } else if early.contains(&call)
                && let Some(local) = arg.direct_local()
                && let Some(unit) = index.function_unit(function)
                && index.expr_unit(call) == Some(unit)
                && let Some(origin) = fresh(index, facts, unit, local)
            {
                inputs
                    .entry(binding)
                    .or_insert_with(Vec::new)
                    .push((origin, arg));
            } else {
                rejected.insert(binding);
            }
        }
    }
    for (binding, count) in records {
        if !rejected.contains(&binding)
            && facts
                .initializers
                .get(&binding)
                .is_some_and(|all| all.len() == count)
        {
            present.insert(binding);
        }
    }
    inputs.retain(|binding, values| {
        !rejected.contains(binding)
            && facts.initializers.get(binding).is_some_and(|all| {
                !all.is_empty()
                    && all.len() == values.len()
                    && all
                        .iter()
                        .all(|source| matches!(source, Source::Location(Location::Local(_))))
            })
    });
    inputs
}
