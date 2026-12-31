//! A handler annotation is not a claim about what rejected the Promise.
//! Check the actual post-dispatch cell before a lifted read can use an Error packet.
use super::{cells::Cells, *};
use typeudon_hir::{
    LiftedErrorMember,
    actions::{read_member, read_member_mut, written_member, written_member_mut},
    definitions::Definitions,
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

pub fn verify_lifted_error_members(program: &mut Program) -> anyhow::Result<()> {
    #[derive(Default)]
    struct Demand {
        sites: HashMap<ExprId, (Origin, LiftedErrorMember)>,
        duplicate: Option<Origin>,
    }
    impl Demand {
        fn add(&mut self, target: &FieldTarget, receiver: &Expr) {
            if let Some(member) = marked(target)
                && self
                    .sites
                    .insert(receiver.id, (receiver.origin, member))
                    .is_some()
            {
                self.duplicate = Some(receiver.origin);
            }
        }
    }
    impl Visit for Demand {
        fn expr(&mut self, expr: &Expr) {
            if let Some((target, receiver)) = read_member(&expr.kind) {
                self.add(target, receiver);
            }
            visit::walk_expr(self, expr);
        }
        fn place(&mut self, place: &Place) {
            if let Some((target, receiver)) = written_member(place) {
                self.add(target, receiver);
            }
            visit::walk_place(self, place);
        }
    }
    let mut demand = Demand::default();
    visit::program(&mut demand, program);
    if demand.sites.is_empty() {
        return Ok(());
    }

    // These facts are built after function/receiver dispatch and cloning. The
    // annotation, or the source call ID before those passes, is not authority.
    let cells = Cells::of(program);
    let written = catch_mutations::bindings(program);
    let mut prove = CatchSites {
        program,
        only: HashMap::default(),
        cells: &cells,
        written: &written,
        formal: None,
        authorized: HashSet::default(),
    };
    for function in program.functions.values() {
        prove.formal = function.parameters.first().and_then(|parameter| {
            (function.is_async
                && matches!(parameter.initialization, ParameterInit::Required)
                && parameter.ty == ValueType::builtin(BuiltinKind::Promise))
            .then_some(parameter.binding)
        });
        // A lifted catch is in a function body, never in a parameter/field initializer.
        for statement in &function.body.statements {
            prove.stmt(statement);
        }
    }
    let unverified = demand.duplicate.or_else(|| {
        demand
            .sites
            .iter()
            .filter(|(id, _)| !prove.authorized.contains(id))
            .min_by_key(|(_, (origin, _))| (origin.start, origin.end))
            .map(|(_, (origin, _))| *origin)
    });
    if let Some(origin) = unverified {
        return Err(Unsupported::reject(
            "reading a member of an annotated Promise rejection requires a proven Error reason",
        )
        .context(At {
            what: "Promise rejection handler",
            origin,
        }));
    }
    // Preserve all obligations on any failure. Only a wholly verified program
    // can replace its internal markers with the ordinary packet reads.
    visit_mut::program(&mut Consume, program);
    Ok(())
}

fn marked(target: &FieldTarget) -> Option<LiftedErrorMember> {
    match target {
        FieldTarget::Builtin(member) => match member {
            BuiltinMember::LiftedErrorMember(member) => Some(*member),
            BuiltinMember::ErrorMessage
            | BuiltinMember::ErrorName
            | BuiltinMember::ErrorClass
            | BuiltinMember::ErrorEncoding
            | BuiltinMember::ErrorArgument
            | BuiltinMember::ErrorReason
            | BuiltinMember::ErrorField(..) => None,
        },
        FieldTarget::MapSize(_)
        | FieldTarget::Behavior(_)
        | FieldTarget::Object { .. }
        | FieldTarget::ObjectPresence { .. }
        | FieldTarget::Native(_)
        | FieldTarget::ArrayLength
        | FieldTarget::StringLength => None,
    }
}

struct CatchSites<'a> {
    program: &'a Program,
    cells: &'a Cells,
    written: &'a HashSet<CatchId>,
    formal: Option<BindingId>,
    /// For each cell a read requires, the functions that may raise anything but such an Error.
    only: HashMap<Option<i32>, HashSet<FunctionId>>,
    authorized: HashSet<ExprId>,
}

impl Visit for CatchSites<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Try {
            body,
            catch: Some(catch),
            catch_binding: Some(binding),
            finalizer: None,
        } = &stmt.kind
            && !self.written.contains(binding)
            && let Some(cell) = protected_cell(body)
            && matches!(cell.kind, ExprKind::Local(id) if self.formal == Some(id))
        {
            struct Uses(CatchId, Vec<(ExprId, LiftedErrorMember)>);
            impl Uses {
                fn add(&mut self, target: &FieldTarget, receiver: &Expr) {
                    if let Some(member) = marked(target)
                        && matches!(receiver.kind, ExprKind::Caught(id) if id == self.0)
                    {
                        self.1.push((receiver.id, member));
                    }
                }
            }
            impl Visit for Uses {
                fn expr(&mut self, expr: &Expr) {
                    if let Some((target, receiver)) = read_member(&expr.kind) {
                        self.add(target, receiver);
                    }
                    visit::walk_expr(self, expr);
                }
                fn place(&mut self, place: &Place) {
                    if let Some((target, receiver)) = written_member(place) {
                        self.add(target, receiver);
                    }
                    visit::walk_place(self, place);
                }
            }
            let mut uses = Uses(*binding, Vec::new());
            for statement in &catch.statements {
                uses.stmt(statement);
            }
            for (site, member) in uses.1 {
                let required = member.required_cell();
                let program = self.program;
                let other = self
                    .only
                    .entry(required)
                    .or_insert_with(|| raising_other(program, required));
                if self
                    .cells
                    .all_rejection_sources_proved(cell, &mut |id| !other.contains(&id))
                {
                    self.authorized.insert(site);
                }
            }
        }
        visit::walk_stmt(self, stmt);
    }
}

/// The protected half of a lifted catch, or the one assignment before a
/// fulfilled handler. No other instruction may generate a reason for it.
fn protected_cell(body: &Block) -> Option<&Expr> {
    if !body.bindings.is_empty() {
        return None;
    }
    // The hoisted async rejection arrow catches the same rejected cell's reason
    // before its own first wait. Only the exact synthetic rethrow is admitted;
    // the enclosing proof still requires the first immutable Promise formal
    // and all closed producer sources to be Error-only.
    if let [
        Stmt {
            kind: StmtKind::Throw(reason),
            ..
        },
    ] = body.statements.as_slice()
        && let ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellReason),
            receiver: Some(cell),
            arguments,
        } = &reason.kind
        && arguments.is_empty()
    {
        return Some(cell);
    }
    let value: &Expr = match body.statements.as_slice() {
        [
            Stmt {
                kind: StmtKind::Eval(value),
                ..
            },
        ] if matches!(value.kind, ExprKind::Await(_)) => value,
        [
            Stmt {
                kind: StmtKind::Return(Some(value)),
                ..
            },
        ]
        | [
            Stmt {
                kind: StmtKind::Eval(value),
                ..
            },
            Stmt {
                kind: StmtKind::Return(None),
                ..
            },
        ] => value,
        [
            Stmt {
                kind:
                    StmtKind::Eval(Expr {
                        kind:
                            ExprKind::Assign {
                                operator: AssignmentOperator::Assign,
                                target: Place::Local(_),
                                value,
                            },
                        ..
                    }),
                ..
            },
        ] => value,
        _ => return None,
    };
    let ExprKind::Await(read) = &value.kind else {
        return None;
    };
    match &read.kind {
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellValue(_, CellRead::Held)),
            receiver: Some(cell),
            arguments,
        } if arguments.is_empty() => Some(cell),
        _ => None,
    }
}

// The producer proof: the raising equations of `Analysis`, solved with a `throw` of an Error
// that holds the cell a read requires not counted.
pub(super) struct Errors<'a> {
    program: &'a Program,
    /// The cell a read requires, or `None` where any Error will do.
    cell: Option<i32>,
    definitions: Definitions<'a>,
    /// The catch bindings already proved to hold nothing but an Error, whose rethrow raises one.
    caught: HashSet<CatchId>,
}

/// The catch bindings that hold nothing but an Error: every value that the protected block, or a
/// function it calls, can raise is one, and nothing assigns the binding. Why the allocations and
/// copies that may raise are not counted: what they raise is an Error.
pub fn error_only_catches(
    program: &Program,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> HashSet<CatchId> {
    /// Whether anything tests a caught value.
    struct Tested(bool);
    impl Visit for Tested {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= matches!(expr.kind, ExprKind::CaughtIsError(_));
            visit::walk_expr(self, expr);
        }
    }
    let mut tested = Tested(false);
    visit::program(&mut tested, program);
    // Why only then: nothing else reads the answer.
    if !tested.0 {
        return HashSet::default();
    }
    let effects = Analysis {
        cells: Cells::of(program),
        written_catches: typeudon_hir::catch_mutations::bindings(program),
        constructors: program.objects.constructors.clone(),
        ..Analysis::default()
    };
    let mut errors = Errors::new(program, None);
    let order: Vec<FunctionId> = program.functions.keys().copied().collect();
    // Why repeated: a rethrow raises an Error only once its own binding is proved to hold one.
    loop {
        let solution = flow::solve_within(
            &Raises {
                program,
                effects: &effects,
                errors: Some(&errors),
            },
            &order,
            budget,
        );
        struct Catches<'a> {
            effects: &'a Analysis,
            errors: &'a Errors<'a>,
            raising: &'a dyn Fn(FunctionId) -> Arc<Reach>,
            proved: Vec<CatchId>,
        }
        impl Visit for Catches<'_> {
            fn stmt(&mut self, stmt: &Stmt) {
                if let StmtKind::Try {
                    body,
                    catch_binding: Some(binding),
                    ..
                } = &stmt.kind
                    && !self.errors.caught.contains(binding)
                    && !self.effects.written_catches.contains(binding)
                    && !self
                        .effects
                        .block_raises(body, self.errors, &mut |id| (self.raising)(id))
                {
                    self.proved.push(*binding);
                }
                visit::walk_stmt(self, stmt);
            }
        }
        let mut catches = Catches {
            effects: &effects,
            errors: &errors,
            raising: &|function| {
                solution
                    .get_shared(function)
                    .cloned()
                    .unwrap_or_else(|| Arc::new(Reach::unaccounted()))
            },
            proved: Vec::new(),
        };
        visit::program(&mut catches, program);
        let proved = catches.proved;
        if proved.is_empty() {
            return errors.caught;
        }
        errors.caught.extend(proved);
    }
}

/// The functions that may raise something else.
pub(super) fn raising_other(program: &Program, cell: Option<i32>) -> HashSet<FunctionId> {
    let effects = Analysis::unproven(program);
    let errors = Errors::new(program, cell);
    let equations = Raises {
        program,
        effects: &effects,
        errors: Some(&errors),
    };
    let order: Vec<FunctionId> = program.functions.keys().copied().collect();
    let solution = flow::solve(&equations, &order);
    order
        .iter()
        .copied()
        .filter(|function| solution.get(*function).is_none_or(|reach| reach.raises))
        .collect()
}

/// A function, a parameter of it when it is that parameter's default which is asked about, and
/// which of the parameters before it (all of them for its returns) got such an Error.
type Key = (FunctionId, Option<usize>, Vec<bool>);

/// The question about one thrown value: the calls and defaults being answered. One that recurs is
/// taken to give such an Error until a value of it is found that is not: the values it does give
/// then come from the other ways through it, however deep it went.
#[derive(Default)]
struct Question {
    /// What each call answered, or is being taken to answer, in this round, for the arguments
    /// that were Errors.
    answers: HashMap<Key, bool>,
    /// Those found to give something else. Only these survive a round.
    refuted: HashSet<Key>,
    /// A round refuted a call, which another may have been taken to answer for.
    changed: bool,
}

impl Question {
    fn answer(&mut self, key: Key, ask: impl FnOnce(&mut Self) -> bool) -> bool {
        if self.refuted.contains(&key) {
            return false;
        }
        if let Some(&answer) = self.answers.get(&key) {
            return answer;
        }
        self.answers.insert(key.clone(), true);
        let answer = ask(self);
        if !answer {
            self.answers.insert(key.clone(), false);
            self.changed |= self.refuted.insert(key);
        }
        answer
    }
}

/// What one body is evaluated with.
#[derive(Default)]
struct Context {
    /// The parameters of the call whose argument is such an Error.
    parameters: HashSet<BindingId>,
    /// The written locals read so far, each taken to hold such an Error until every value
    /// written to it has been asked about.
    read: HashSet<BindingId>,
    unasked: Vec<BindingId>,
}

impl<'a> Errors<'a> {
    fn new(program: &'a Program, cell: Option<i32>) -> Self {
        Self {
            program,
            cell,
            definitions: Definitions::of(program),
            caught: HashSet::default(),
        }
    }

    /// Whether what `throw value` raises is such an Error. Evaluating `value` is the caller's.
    pub(super) fn admits(
        &self,
        value: &Expr,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        let mut question = Question::default();
        loop {
            question.answers.clear();
            question.changed = false;
            let mut context = Context::default();
            let answer = self.gives(value, &mut context, cells, raises, &mut question)
                && self.settles(&mut context, cells, raises, &mut question);
            if !question.changed {
                return answer;
            }
        }
    }

    /// Whether every value written to a local that `context` read is such an Error.
    fn settles(
        &self,
        context: &mut Context,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
        question: &mut Question,
    ) -> bool {
        while let Some(binding) = context.unasked.pop() {
            let written = self.definitions.assigned(binding);
            let Some(values) = written.and_then(|written| written.values.as_ref()) else {
                return false;
            };
            if !values
                .iter()
                .all(|value| self.gives(value, context, cells, raises, question))
            {
                return false;
            }
        }
        true
    }

    fn gives(
        &self,
        value: &Expr,
        context: &mut Context,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
        question: &mut Question,
    ) -> bool {
        match &value.kind {
            ExprKind::New {
                target: NewTarget::Builtin(BuiltinKind::Error, _),
                arguments,
            } => error_packet(arguments, self.cell),
            // A factory, or a constructor of a subclass, which answers with the object it is
            // given.
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } => self.returns(*function, arguments, context, cells, raises, question),
            ExprKind::Caught(binding) => self.caught.contains(binding),
            // The reason of a cell is rethrown.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellReason),
                receiver: Some(cell),
                ..
            } => !cells.may_reject(cell, raises),
            ExprKind::Conditional { yes, no, .. } => {
                self.gives(yes, context, cells, raises, question)
                    && self.gives(no, context, cells, raises, question)
            }
            ExprKind::Local(binding) => {
                if let Some(declaration) = self.definitions.declaration(*binding) {
                    return self.gives(&declaration.initializer, context, cells, raises, question);
                }
                let parameter = context.parameters.contains(binding);
                match self.definitions.assigned(*binding) {
                    Some(written) => {
                        if context.read.insert(*binding) {
                            context.unasked.push(*binding);
                        }
                        parameter || written.declared
                    }
                    None => parameter,
                }
            }
            _ => false,
        }
    }

    /// Whether every value a call of `function` answers with is such an Error.
    fn returns(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        context: &mut Context,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
        question: &mut Question,
    ) -> bool {
        let Some(callee) = self.program.functions.get(&function) else {
            return false;
        };
        // Falling off the end answers with `undefined`.
        if callee.is_async || sequence(&callee.body.statements) & NORMAL != 0 {
            return false;
        }
        // Why an argument's kind of parameter does not matter: such an Error is not `undefined`,
        // so it is what the parameter holds on entry, whether or not it has a default.
        let mut inside = Context::default();
        let mut passed = Vec::with_capacity(callee.parameters.len());
        for (position, parameter) in callee.parameters.iter().enumerate() {
            let admitted = match (arguments.get(position), &parameter.initialization) {
                (Some(argument), _) => self.gives(argument, context, cells, raises, question),
                // Asked apart from the body: another call with the same key may give the argument.
                (None, ParameterInit::Default(value)) => {
                    let mut default = Context {
                        parameters: inside.parameters.clone(),
                        ..Context::default()
                    };
                    question.answer((function, Some(position), passed.clone()), |question| {
                        self.gives(value, &mut default, cells, raises, question)
                            && self.settles(&mut default, cells, raises, question)
                    })
                }
                (None, ParameterInit::Required | ParameterInit::Optional) => false,
            };
            if admitted {
                inside.parameters.insert(parameter.binding);
            }
            passed.push(admitted);
        }
        struct Every<F>(F, bool);
        impl<F: FnMut(Option<&Expr>) -> bool> Visit for Every<F> {
            fn stmt(&mut self, stmt: &Stmt) {
                if let StmtKind::Return(value) = &stmt.kind {
                    self.1 &= (self.0)(value.as_ref());
                }
                visit::walk_stmt(self, stmt);
            }
        }
        question.answer((function, None, passed), |question| {
            let mut every = Every(
                |value: Option<&Expr>| {
                    value.is_some_and(|value| {
                        self.gives(value, &mut inside, cells, raises, question)
                    })
                },
                true,
            );
            for statement in &callee.body.statements {
                every.stmt(statement);
            }
            every.1 && self.settles(&mut inside, cells, raises, question)
        })
    }
}

/// Whether an Error construction holds the `required` cell. An Error subclass passes its
/// message, class tag, name and then each property as a cell number and a value.
fn error_packet(arguments: &[Expr], required: Option<i32>) -> bool {
    required.is_none_or(|cell| {
        arguments.get(3..).is_some_and(|properties| {
            properties.chunks(2).any(|pair| {
                matches!(pair[0].kind, ExprKind::Literal(Literal::Int32(held)) if held == cell)
            })
        })
    })
}

struct Consume;

impl Consume {
    fn restore(target: &mut FieldTarget) {
        if let Some(member) = marked(target) {
            *target = FieldTarget::Builtin(member.member());
        }
    }
}

impl VisitMut for Consume {
    fn expr(&mut self, expr: &mut Expr) {
        if let Some((target, _)) = read_member_mut(&mut expr.kind) {
            Self::restore(target);
        }
        visit_mut::walk_expr(self, expr);
    }
    fn place(&mut self, place: &mut Place) {
        if let Some((target, _)) = written_member_mut(place) {
            Self::restore(target);
        }
        visit_mut::walk_place(self, place);
    }
}
