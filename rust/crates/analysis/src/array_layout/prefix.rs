//! A lower bound on the initialized prefix of an array that holds throughout its
//! lifetime. The components already join arguments, returns and aliases.
//! Unlike the flow-sensitive extents, this proof needs no optimistic presence
//! assumption or iteration: every possible allocation supplies a lower bound,
//! and any operation that could destroy it invalidates the component.
use super::{Analysis, Inputs};
use crate::array_kinds::{Kind, Kinds};
use crate::hir::*;
use crate::host_effects::{Reach, ResultKind, host_effect};
use std::collections::VecDeque;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::{HashMap, HashSet};

#[derive(Default)]
pub(super) struct Facts {
    pub(super) bounds: HashMap<u32, u32>,
    pub(super) reads: HashSet<ExprId>,
}

struct Inventory<'a> {
    layout: &'a Analysis,
    inputs: &'a Inputs<'a>,
    invalid: HashSet<u32>,
    seeds: HashMap<ExprId, u32>,
    grows: Vec<(u32, ExprId)>,
    gaps: HashSet<u32>,
    rearranged: HashSet<u32>,
    reads: Vec<(ExprId, u32, ExprId)>,
    copies: Vec<(u32, u32, ExprId)>,
}

impl Inventory<'_> {
    fn component(&self, expr: &Expr) -> Option<u32> {
        self.layout.expressions.get(&expr.id).copied()
    }

    fn invalidate(&mut self, expr: &Expr) {
        if let Some(c) = self.component(expr) {
            self.invalid.insert(c);
        }
    }

    fn present(&self, expr: &Expr) -> bool {
        self.inputs.extents.value_present(expr)
    }

    fn receiver_effect(&mut self, host: HostCall, receiver: &Expr, args: &[Expr]) {
        let Some(c) = self.component(receiver) else {
            return;
        };
        match host {
            HostCall::ArrayFill if args.len() == 1 && self.present(&args[0]) => {
                // The new array is not published until fill returns. The result
                // aliases the allocation; a fill on any other receiver is not a seed.
                if let ExprKind::New {
                    target: NewTarget::Array(_),
                    arguments,
                } = &receiver.kind
                    && let [length] = arguments.as_slice()
                    && let Some(range) = self.inputs.ranges.get(length.id)
                    && range.array_index()
                {
                    // A minimum length is enough for a fully initialized array.
                    self.seeds.insert(receiver.id, range.min as u32);
                }
            }
            HostCall::ArrayPush | HostCall::ArrayPushHole => {
                if host == HostCall::ArrayPushHole || args.iter().any(|a| !self.present(a)) {
                    self.gaps.insert(c);
                }
            }
            HostCall::ArrayUnshift if args.iter().all(|a| self.present(a)) => {}
            HostCall::ArrayReverse | HostCall::ArrayCopyWithin => {
                self.rearranged.insert(c);
            }
            // A removal may eventually shorten the array below any positive
            // fixed prefix, even though it preserves packedness.
            HostCall::ArrayPop
            | HostCall::ArrayShift
            | HostCall::ArraySplice
            | HostCall::ArrayFill
            | HostCall::ArrayUnshift => {
                self.invalid.insert(c);
            }
            _ => {
                let effect = host_effect(&host);
                if effect.reach != Reach::Contained || effect.retains || !effect.reads_only() {
                    self.invalid.insert(c);
                }
            }
        }
    }
}

impl Visit for Inventory<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(c) = self.component(expr) {
            // Every producer must be accounted for. Merely joining a known
            // allocation with an opaque or otherwise unmodelled result cannot
            // turn the latter into a known initialized array.
            match &expr.kind {
                ExprKind::Array { items, .. } => {
                    let count = items
                        .iter()
                        .take_while(
                            |item| matches!(item, ArrayItem::Element(value) if self.present(value)),
                        )
                        .count() as u32;
                    self.seeds.insert(expr.id, count);
                    if count as usize != items.len() {
                        self.gaps.insert(c);
                    }
                }
                ExprKind::New {
                    target: NewTarget::Array(_),
                    ..
                }
                | ExprKind::Local(_)
                | ExprKind::Conditional { .. }
                | ExprKind::Logical { .. }
                | ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    ..
                }
                | ExprKind::Call {
                    target: CallTarget::Project { .. },
                    ..
                } => {}
                ExprKind::Call {
                    target: CallTarget::Host(host),
                    ..
                } if host_effect(host).result == ResultKind::Receiver
                    && matches!(
                        host,
                        HostCall::ArrayFill | HostCall::ArrayReverse | HostCall::ArrayCopyWithin
                    ) => {}
                _ => {
                    self.invalid.insert(c);
                }
            }
        }
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                if let Some(c) = self.component(array) {
                    self.reads.push((expr.id, c, index.id));
                }
            }
            ExprKind::Assign {
                target: Place::Index { array, index },
                operator,
                value,
            } => {
                if let Some(c) = self.component(array) {
                    if (*operator == AssignmentOperator::Assign
                        || operator.to_logical_operator().is_some())
                        && !self.present(value)
                    {
                        if let ExprKind::Index(typeudon_hir::IndexRead {
                            array: source,
                            index: at,
                            ..
                        }) = &value.kind
                            && let Some(source) = self.component(source)
                        {
                            self.copies.push((c, source, at.id));
                        } else {
                            self.invalid.insert(c);
                        }
                    }
                    self.grows.push((c, index.id));
                }
            }
            ExprKind::Update {
                target: Place::Index { array, index },
                ..
            } => {
                if let Some(c) = self.component(array) {
                    self.grows.push((c, index.id));
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.receiver_effect(*host, receiver, arguments);
                }
                let effect = host_effect(host);
                if effect.reach != Reach::Contained || effect.retains || !effect.reads_only() {
                    for argument in arguments {
                        self.invalidate(argument);
                    }
                }
            }
            ExprKind::New { target, arguments }
                if !matches!(target, NewTarget::Constructor { .. }) =>
            {
                for argument in arguments {
                    self.invalidate(argument);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }

    fn place(&mut self, place: &Place) {
        if let Place::Field {
            target: FieldTarget::ArrayLength,
            receiver: Some(array),
        } = place
        {
            self.invalidate(array);
        }
        visit::walk_place(self, place);
    }
}

/// `exposed` is `array_mutation::pooled_allocations` of `program`.
pub(super) fn analyze(
    program: &Program,
    layout: &Analysis,
    inputs: &Inputs<'_>,
    exposed: &dyn Fn(ExprId) -> bool,
) -> Facts {
    if layout.allocations.is_empty() {
        return Facts::default();
    }
    let mut scan = Inventory {
        layout,
        inputs,
        invalid: layout.unclosed.clone(),
        seeds: HashMap::default(),
        grows: Vec::new(),
        gaps: HashSet::default(),
        rearranged: HashSet::default(),
        reads: Vec::new(),
        copies: Vec::new(),
    };
    // Persistent or external values may be supplied before the first observed
    // assignment. Unknown carriers and implicit call entry points are excluded.
    scan.invalid.extend(layout.fields.values().copied());
    scan.invalid.extend(
        program
            .modules
            .iter()
            .filter_map(|d| layout.bindings.get(&d.binding.id).copied()),
    );
    let open = crate::call_graph::open_functions(program);
    for f in program.functions.values() {
        for parameter in &f.parameters {
            if open.contains(&f.id) || !matches!(parameter.initialization, ParameterInit::Required)
            {
                scan.invalid
                    .extend(layout.bindings.get(&parameter.binding).copied());
            }
        }
    }
    visit::program(&mut scan, program);
    let mut bounds: HashMap<u32, u32> = HashMap::default();
    for (&id, &c) in &layout.allocations {
        let n = scan.seeds.get(&id).copied().unwrap_or(0);
        if n == 0 || scan.invalid.contains(&c) {
            scan.invalid.insert(c);
            continue;
        }
        bounds
            .entry(c)
            .and_modify(|old| *old = (*old).min(n))
            .or_insert(n);
    }
    for (c, index) in scan.grows {
        if !bounds.get(&c).is_some_and(|n| {
            inputs
                .ranges
                .get(index)
                .is_some_and(|r| r.array_index() && r.max < i64::from(*n))
        }) {
            scan.gaps.insert(c);
        }
    }
    // Drop components with no complete allocation seed before requesting the
    // more expensive escape inventory. A known allocation is insufficient if
    // another producer, or an unmodelled alias, can reach the same component.
    bounds.retain(|c, _| {
        !scan.invalid.contains(c) && !(scan.rearranged.contains(c) && scan.gaps.contains(c))
    });
    let kinds = Kinds::new(program);
    struct Collect<'k> {
        kinds: &'k Kinds,
        found: &'k mut HashSet<ExprId>,
    }
    impl Visit for Collect<'_> {
        fn expr(&mut self, expr: &Expr) {
            if matches!(self.kinds.expr(expr), Kind::Array(_)) {
                self.found.insert(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut arrays = HashSet::default();
    visit::program(
        &mut Collect {
            kinds: &kinds,
            found: &mut arrays,
        },
        program,
    );
    for (&id, &c) in &layout.expressions {
        if bounds.contains_key(&c)
            && (!arrays.contains(&id) || !inputs.mutations.closed_stable_origin(id))
        {
            bounds.remove(&c);
        }
    }
    if bounds.is_empty() {
        return Facts::default();
    }
    for (&id, &c) in &layout.allocations {
        if bounds.contains_key(&c) && exposed(id) {
            bounds.remove(&c);
        }
    }

    // Each surviving seed establishes its prefix before publication. A store
    // copying an element from another seeded origin preserves the invariant if
    // the index is within that origin's prefix. Invalidations flow backwards
    // along these store dependencies; cycles (including swaps) have a genuine
    // base case at allocation and are justified by induction over writes.
    // This is a finite may-clear worklist, not a speculative range/presence
    // solve: integer ranges are fixed, and a component is removed at most once.
    let inside = |bounds: &HashMap<u32, u32>, c, index| {
        bounds.get(&c).is_some_and(|n| {
            inputs
                .ranges
                .get(index)
                .is_some_and(|r| r.array_index() && r.max < i64::from(*n))
        })
    };
    let mut dependents: HashMap<u32, Vec<u32>> = HashMap::default();
    let mut invalid = VecDeque::new();
    for (target, source, index) in scan.copies {
        if inside(&bounds, source, index) {
            dependents.entry(source).or_default().push(target);
        } else {
            invalid.push_back(target);
        }
    }
    while let Some(c) = invalid.pop_front() {
        if bounds.remove(&c).is_some() {
            invalid.extend(dependents.get(&c).into_iter().flatten().copied());
        }
    }
    let reads = scan
        .reads
        .into_iter()
        .filter_map(|(id, c, index)| inside(&bounds, c, index).then_some(id))
        .collect();
    Facts { bounds, reads }
}
