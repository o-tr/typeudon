//! Which stores of a tree can put one object in twice because a later or an outer
//! evaluation of the same store receives it again.
//!
//! One store expression outside every loop stores each object once only while what it receives was
//! made by the evaluation that stores it. A body that several calls share, a recursive one above
//! all, also receives objects through its parameters (`const r = given ?? { v: 1 }`) and reads them
//! back out of what its inner calls returned (`const r = rest[0] ?? { v: 1 }`). A per-call copy
//! that runs once receives only what its one caller made for it, so it is not held to this.
use super::*;
use crate::hir::visit::{self, Visit};
use typeudon_hir::call_graph;

#[derive(Default)]
pub(super) struct Carried {
    pub(super) iteration: HashSet<Site>,
    parameters: HashMap<FunctionId, Vec<BindingId>>,
    recursive: HashSet<FunctionId>,
    /// The functions a call still names: bodies that are no copy made for one call.
    shared: HashSet<FunctionId>,
    /// The parameters that receive no object but one allocated for that very call.
    made: HashSet<BindingId>,
    /// In a recursive body: a stored operand and a site it can receive from a value it did not
    /// just make.
    unfresh: HashSet<(ExprId, Site)>,
}

impl Carried {
    pub(super) fn of(program: &Program, escape: &Escape, graph: &call_graph::Analysis) -> Self {
        let mut carried = Self {
            made: made_parameters(program, escape),
            ..Self::default()
        };
        for (&id, function) in &program.functions {
            carried
                .parameters
                .insert(id, function.parameters.iter().map(|p| p.binding).collect());
            // Why only what the solve reaches: an export wrapper's call of its method is the
            // transport, not a second evaluation.
            if escape.reachable.contains(&id) {
                carried.shared.extend(graph.callees(id).iter().copied());
            }
            if graph.recursive(id) {
                carried.recursive.insert(id);
            }
        }
        let fresh = Freshness::solve(program, escape, graph, &carried);
        for &id in &carried.recursive {
            let function = &program.functions[&id];
            let mut walk = Stores {
                fresh: &fresh,
                escape,
                function: id,
                unfresh: &mut carried.unfresh,
            };
            // Why not the statements alone: a parameter default or a field initializer of
            // the body stores too.
            visit::function(&mut walk, function);
            // The initializer of a field is itself stored.
            for field in function.object_fields.iter().flatten() {
                if let Some(value) = &field.initializer {
                    walk.operand(value);
                }
            }
        }
        carried
    }

    /// Whether the store `at` of `function` can receive `child` from an earlier or an inner
    /// evaluation, and not only from the allocation it has just run.
    pub(super) fn again(
        &self,
        escape: &Escape,
        function: FunctionId,
        at: ExprId,
        child: Site,
    ) -> bool {
        (self.recursive.contains(&function) && self.unfresh.contains(&(at, child)))
            || (self.repeats(escape, function) && self.given(escape, function).contains(&child))
    }

    /// Whether `function` may be evaluated more than once for one tree: a recursive or
    /// shared body, or a copy whose call, or a caller's call, sits in a loop.
    fn repeats(&self, escape: &Escape, mut function: FunctionId) -> bool {
        loop {
            if self.recursive.contains(&function) {
                return true;
            }
            let Some(site) = escape.clone_sites.get(&function) else {
                return self.shared.contains(&function);
            };
            if escape
                .contexts
                .get(&site.call)
                .is_some_and(|(_, loops)| !loops.is_empty())
            {
                return true;
            }
            function = site.caller;
        }
    }

    /// The sites the parameters of `function` and its `this` reach.
    fn given(&self, escape: &Escape, function: FunctionId) -> HashSet<Site> {
        let mut pending: Vec<Site> = self
            .parameters
            .get(&function)
            .into_iter()
            .flatten()
            .filter(|binding| !self.made.contains(binding))
            .filter_map(|binding| escape.locals.get(binding))
            .chain(escape.this.get(&function))
            .flat_map(|held| held.sites.iter().copied())
            .collect();
        let mut reached = HashSet::default();
        while let Some(site) = pending.pop() {
            if reached.insert(site) {
                pending.extend(escape.storage_children(&site));
            }
        }
        reached
    }
}

/// The required parameters that every call of the program hands an allocation expression or a
/// literal, which holds no object.
fn made_parameters(program: &Program, escape: &Escape) -> HashSet<BindingId> {
    struct Calls<'a> {
        program: &'a Program,
        escape: &'a Escape,
        made: HashSet<BindingId>,
        other: HashSet<BindingId>,
    }
    impl Visit for Calls<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } = &expr.kind
                && let Some(function) = self.program.functions.get(function)
            {
                for (position, parameter) in function.parameters.iter().enumerate() {
                    let made = matches!(parameter.initialization, ParameterInit::Required)
                        && arguments.get(position).is_some_and(|value| {
                            matches!(value.kind, ExprKind::Literal(_))
                                || self.escape.allocation(value).is_some()
                        });
                    if made {
                        self.made.insert(parameter.binding);
                    } else {
                        self.other.insert(parameter.binding);
                    }
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut calls = Calls {
        program,
        escape,
        made: HashSet::default(),
        other: HashSet::default(),
    };
    // A call in a module or field initializer hands its arguments over too.
    visit::initializers(&mut calls, program);
    for (id, function) in &program.functions {
        if escape.reachable.contains(id) {
            visit::function(&mut calls, function);
        }
    }
    calls.made.difference(&calls.other).copied().collect()
}

/// Which expressions of the recursive bodies answer, at each evaluation, objects that no earlier
/// evaluation answered.
struct Freshness<'a> {
    escape: &'a Escape,
    graph: &'a call_graph::Analysis,
    /// The locals whose every value is such a one.
    locals: HashSet<BindingId>,
    /// The recursion components that return such a value on every path.
    components: HashSet<usize>,
}

impl<'a> Freshness<'a> {
    /// Assume every local and every recursion is fresh, then withdraw those a value contradicts.
    fn solve(
        program: &Program,
        escape: &'a Escape,
        graph: &'a call_graph::Analysis,
        carried: &Carried,
    ) -> Self {
        let mut fresh = Self {
            escape,
            graph,
            locals: carried.made.clone(),
            components: carried
                .recursive
                .iter()
                .map(|&id| graph.component(id))
                .collect(),
        };
        let mut declared = Declared::default();
        for id in &carried.recursive {
            visit::function(&mut declared, &program.functions[id]);
        }
        fresh.locals.extend(declared.0);
        loop {
            let before = (fresh.locals.len(), fresh.components.len());
            for &id in &carried.recursive {
                let mut withdraw = Withdraw {
                    fresh: &mut fresh,
                    component: graph.component(id),
                };
                visit::function(&mut withdraw, &program.functions[&id]);
            }
            if before == (fresh.locals.len(), fresh.components.len()) {
                return fresh;
            }
        }
    }

    fn fresh(&self, value: &Expr) -> bool {
        if self.escape.allocation(value).is_some() {
            return true;
        }
        match &value.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Local(id) => self.locals.contains(id),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.components.contains(&self.graph.component(*function)),
            ExprKind::Conditional { yes, no, .. } => self.fresh(yes) && self.fresh(no),
            ExprKind::Logical { left, right, .. } => self.fresh(left) && self.fresh(right),
            _ => false,
        }
    }
}

/// The locals the recursive bodies declare. A loop or catch variable is bound to no expression
/// this can judge, so it is none of them.
#[derive(Default)]
struct Declared(HashSet<BindingId>);

impl Visit for Declared {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations) = &stmt.kind {
            self.0
                .extend(declarations.iter().map(|declared| declared.binding.id));
        }
        visit::walk_stmt(self, stmt);
    }
}

struct Withdraw<'f, 'a> {
    fresh: &'f mut Freshness<'a>,
    component: usize,
}

impl Withdraw<'_, '_> {
    fn bind(&mut self, binding: BindingId, value: &Expr) {
        if !self.fresh.fresh(value) {
            self.fresh.locals.remove(&binding);
        }
    }
}

impl Visit for Withdraw<'_, '_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                for declared in declarations {
                    self.bind(declared.binding.id, &declared.initializer);
                }
            }
            StmtKind::Return(Some(value)) if !self.fresh.fresh(value) => {
                self.fresh.components.remove(&self.component);
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Assign {
            target: Place::Local(binding),
            value,
            ..
        } = &expr.kind
        {
            self.bind(*binding, value);
        }
        visit::walk_expr(self, expr);
    }
}

struct Stores<'a> {
    fresh: &'a Freshness<'a>,
    escape: &'a Escape,
    function: FunctionId,
    unfresh: &'a mut HashSet<(ExprId, Site)>,
}

impl Stores<'_> {
    /// The transfer records a store under the operand it takes the value from.
    fn operand(&mut self, value: &Expr) {
        if self.fresh.fresh(value) {
            return;
        }
        for site in self.escape.points(self.function, value).sites {
            self.unfresh.insert((value.id, site));
        }
    }

    /// A spread stores what its operand holds, not the operand.
    fn spread(&mut self, value: &Expr) {
        if self.fresh.fresh(value) {
            return;
        }
        for site in self.escape.points(self.function, value).sites {
            for &held in self.escape.storage_children(&site) {
                self.unfresh.insert((value.id, held));
            }
        }
    }
}

impl Visit for Stores<'_> {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Call { arguments, .. } | ExprKind::New { arguments, .. } => {
                for argument in arguments {
                    self.operand(argument);
                }
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    match field {
                        RecordItem::Field(_, value) => self.operand(value),
                        RecordItem::Spread { value, .. } => self.spread(value),
                        RecordItem::Presence(..) => {}
                    }
                }
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) => self.operand(value),
                        ArrayItem::Spread(value) => self.spread(value),
                        ArrayItem::Guarded { value, .. } => self.operand(value),
                    }
                }
            }
            ExprKind::Assign { value, .. } => self.operand(value),
            // None of these keeps an object it is given. Why each is named: a new construct
            // must not be taken to store nothing before someone has decided that it does.
            ExprKind::Get { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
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
            | ExprKind::Index(_)
            | ExprKind::Update { .. }
            | ExprKind::Template { .. } => {}
        }
        visit::walk_expr(self, expr);
    }
}
