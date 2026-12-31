//! Concrete catch-packet projections share the resolved exception equations.
use super::{cells::Cells, *};
use typeudon_hir::{definitions::Definitions, visit, *};

/// A proposed exact class reason is not a proof. Only construction of that
/// physical class, or its unchanging ordinary declaration/conditional
/// aliases, can establish the payload.
struct ObjectReasons<'p> {
    shape: ShapeId,
    known: &'p HashMap<BindingId, ShapeId>,
}

fn object_shape(value: &Expr, known: &HashMap<BindingId, ShapeId>) -> Option<ShapeId> {
    match &value.kind {
        ExprKind::New {
            target:
                NewTarget::Ready(shape)
                | NewTarget::Constructor {
                    shape: Some(shape), ..
                },
            ..
        } => Some(*shape),
        ExprKind::Local(binding) | ExprKind::Module(binding) => known.get(binding).copied(),
        ExprKind::Conditional { yes, no, .. } => {
            let shape = object_shape(yes, known)?;
            (object_shape(no, known) == Some(shape)).then_some(shape)
        }
        ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::Get { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. }
        | ExprKind::Caught(_)
        | ExprKind::New { .. } => None,
    }
}

impl ReasonFilter for ObjectReasons<'_> {
    fn admits(&self, value: &Expr, _: &Cells, _: &mut dyn FnMut(FunctionId) -> bool) -> bool {
        object_shape(value, self.known) == Some(self.shape)
    }
}

#[derive(Default)]
struct Requests<'p> {
    bodies: HashMap<CatchId, Option<&'p Block>>,
    active: Vec<CatchId>,
    sites: Vec<(Origin, Option<CatchId>, ShapeId)>,
}

impl<'p> Requests<'p> {
    fn statement(&mut self, stmt: &'p Stmt) {
        match &stmt.kind {
            StmtKind::Try {
                body,
                catch,
                catch_binding,
                finalizer,
            } => {
                for stmt in &body.statements {
                    self.statement(stmt);
                }
                if let Some(catch) = catch {
                    if let Some(binding) = catch_binding {
                        self.bodies
                            .entry(*binding)
                            .and_modify(|held| *held = None)
                            .or_insert(Some(body));
                        self.active.push(*binding);
                    }
                    for stmt in &catch.statements {
                        self.statement(stmt);
                    }
                    if catch_binding.is_some() {
                        self.active.pop();
                    }
                }
                if let Some(finalizer) = finalizer {
                    for stmt in &finalizer.statements {
                        self.statement(stmt);
                    }
                }
            }
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_) => visit::for_each_stmt_child(stmt, |child| self.child(child)),
        }
    }

    fn child(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Stmt(stmt) => self.statement(stmt),
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.child(child))
            }
            visit::Child::Expr(expr) => {
                match &expr.kind {
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::ReasonPacketValue(ty)),
                        receiver,
                        arguments,
                    } => {
                        if let Some(PayloadKind::Object(shape)) = ty.payload {
                            let binding = receiver.as_deref().and_then(Expr::direct_catch).filter(
                                |binding| {
                                    !ty.nullable()
                                        && arguments.is_empty()
                                        && self.active.contains(binding)
                                },
                            );
                            self.sites.push((expr.origin, binding, shape));
                        }
                    }
                    ExprKind::Await(_)
                    | ExprKind::PromiseThen { .. }
                    | ExprKind::Local(_)
                    | ExprKind::CaughtIsError(_)
                    | ExprKind::SetCaughtScalar { .. }
                    | ExprKind::ViewUpcast { .. }
                    | ExprKind::ViewDowncast { .. }
                    | ExprKind::ViewIs { .. }
                    | ExprKind::MixedNarrow { .. }
                    | ExprKind::NumberText { .. }
                    | ExprKind::Literal(_)
                    | ExprKind::Module(_)
                    | ExprKind::This
                    | ExprKind::Unary { .. }
                    | ExprKind::Binary { .. }
                    | ExprKind::Logical { .. }
                    | ExprKind::Conditional { .. }
                    | ExprKind::Assign { .. }
                    | ExprKind::Update { .. }
                    | ExprKind::Call { .. }
                    | ExprKind::New { .. }
                    | ExprKind::Get { .. }
                    | ExprKind::Index(_)
                    | ExprKind::Record { .. }
                    | ExprKind::Array { .. }
                    | ExprKind::Template { .. }
                    | ExprKind::Caught(_) => {}
                }
                visit::for_each_expr_child(expr, |child| self.child(child));
            }
        }
    }
}

/// Authenticate the actual lexical packet and all its reaching throw
/// origins, after dispatch and copying. A missing producer, unknown call,
/// incompatible class, native error or catch rewrite keeps the typed refusal.
pub fn verify_caught_object_reads(
    program: &Program,
    budget: &crate::hir::budget::CompilationBudget,
    verified_ends: &HashSet<StmtId>,
) -> anyhow::Result<()> {
    let mut requests = Requests::default();
    for value in visit::entry_initializers(program).filter_map(visit::EntryInitializer::expression)
    {
        requests.child(visit::Child::Expr(value));
    }
    for function in program.functions.values() {
        for value in visit::function_initializers(function) {
            requests.child(visit::Child::Expr(value));
        }
        for stmt in &function.body.statements {
            requests.statement(stmt);
        }
    }
    if requests.sites.is_empty() {
        return Ok(());
    }
    let mut effects = Analysis::unproven(program);
    // The caller has already proved each checker-requested synthetic end
    // unreachable by the ordinary runtime completion proof. Its placeholder
    // throw is not an actual reason; arbitrary dead source throws are not
    // omitted here.
    effects.dead_statements.extend(verified_ends);
    let mut groups: HashMap<ShapeId, HashMap<CatchId, Origin>> = HashMap::default();
    let missing = |origin| {
        Unsupported::reject("caught object conversion requires a proven exact class reason")
            .context(At {
                what: "caught value",
                origin,
            })
    };
    for (origin, binding, shape) in requests.sites {
        let binding = binding
            .filter(|binding| {
                !effects.catch_is_written(*binding)
                    && requests.bodies.get(binding).is_some_and(Option::is_some)
            })
            .ok_or_else(|| missing(origin))?;
        groups
            .entry(shape)
            .or_default()
            .entry(binding)
            .and_modify(|held| {
                if (origin.start, origin.end) < (held.start, held.end) {
                    *held = origin;
                }
            })
            .or_insert(origin);
    }
    let order: Vec<_> = program.functions.keys().copied().collect();
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|(shape, _)| *shape);
    let known = Definitions::of(program)
        .derive(|declaration, known| object_shape(&declaration.initializer, known));
    for (shape, sites) in groups {
        let reasons = ObjectReasons {
            shape,
            known: &known,
        };
        let equations = Raises {
            program,
            effects: &effects,
            errors: Some(&reasons),
        };
        let solution = flow::solve_within(&equations, &order, budget);
        let mut sites: Vec<_> = sites.into_iter().collect();
        sites.sort_by_key(|(_, origin)| (origin.start, origin.end));
        for (binding, origin) in sites {
            if effects.block_raises(
                requests.bodies[&binding].expect("verified unique catch"),
                &reasons,
                &mut |function| {
                    solution
                        .get_shared(function)
                        .cloned()
                        .unwrap_or_else(|| Arc::new(Reach::unaccounted()))
                },
            ) {
                return Err(missing(origin));
            }
        }
    }
    Ok(())
}
