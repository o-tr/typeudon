//! Split an exported method into a guarded pair: a private copy whose listed Number parameters
//! are fed only exact Int32 values, and the original, which tests its arguments and calls the copy
//! when they qualify. Each `FunctionId` keeps one body, so a copy needs identities of its own
//! rather than a shared body.
use anyhow::{Result, anyhow, bail};
use typeudon_hir::HashMap;
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// An open function and the indices of its Number parameters the copy receives as Int32.
pub struct Split {
    pub function: FunctionId,
    pub parameters: Vec<usize>,
}

/// The first identity of the functions the frontend synthesizes from the top of the range
/// downward (event dispatchers, made helpers), which a copy's identity must stay below.
/// Lower bound for callable identities synthesized outside the authored ID space.
pub const SYNTHETIC_FUNCTIONS: u32 = 0x8000_0000;

#[derive(Default)]
/// Allocates identities that nothing in a HIR program names: neither its code nor the facts it
/// keeps by identity. The one owner of fresh identities.
pub struct Next {
    function: u32,
    binding: u32,
    expression: u32,
    statement: u32,
    catch: u32,
}

impl Next {
    pub fn expression(&mut self) -> Result<ExprId> {
        Ok(ExprId(Self::take(&mut self.expression)?))
    }

    /// The first free binding identity and every binding the program names has been observed.
    pub fn next_binding(&mut self) -> Result<u32> {
        Self::take(&mut self.binding)
    }

    /// An identity for a function that is copied later, by `copy_sliced_function_as`.
    pub(super) fn reserve_function(&mut self) -> Result<FunctionId> {
        if self.function >= SYNTHETIC_FUNCTIONS {
            bail!("HIR identity overflow");
        }
        Ok(FunctionId(Self::take(&mut self.function)?))
    }

    pub(super) fn named_expression(&mut self, id: ExprId) {
        Self::observe(&mut self.expression, id.0);
    }
    pub(super) fn named_binding(&mut self, id: BindingId) {
        Self::observe(&mut self.binding, id.0);
    }
    /// The top of the range is the frontend's synthesized functions, which copies stay below.
    pub(super) fn named_function(&mut self, id: FunctionId) {
        if id.0 < SYNTHETIC_FUNCTIONS {
            Self::observe(&mut self.function, id.0);
        }
    }

    fn observe(slot: &mut u32, id: u32) {
        *slot = (*slot).max(id.saturating_add(1));
    }
    fn take(slot: &mut u32) -> Result<u32> {
        let id = *slot;
        *slot = slot
            .checked_add(1)
            .ok_or_else(|| anyhow!("HIR identity overflow"))?;
        Ok(id)
    }
    fn block_seen(&mut self, block: &Block) {
        for binding in &block.bindings {
            Self::observe(&mut self.binding, binding.id.0);
        }
    }
}

impl Visit for Next {
    fn expr(&mut self, expr: &Expr) {
        Self::observe(&mut self.expression, expr.id.0);
        if let ExprKind::Local(id) | ExprKind::Module(id) = expr.kind {
            Self::observe(&mut self.binding, id.0);
        }
        if let ExprKind::Caught(id)
        | ExprKind::CaughtIsError(id)
        | ExprKind::SetCaughtScalar { binding: id, .. } = expr.kind
        {
            Self::observe(&mut self.catch, id.0);
        }
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &expr.kind
        {
            for handler in [fulfilled, rejected].into_iter().flatten() {
                for parameter in &handler.parameters {
                    Self::observe(&mut self.binding, parameter.id.0);
                }
                for capture in &handler.captures {
                    Self::observe(&mut self.binding, capture.0);
                }
                for capture in &handler.captures_caught {
                    Self::observe(&mut self.catch, capture.0);
                }
                if let PromiseHandlerBody::Block(block) = &handler.body {
                    self.block_seen(block);
                }
            }
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(id) | Place::Module(id) = place {
            Self::observe(&mut self.binding, id.0);
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        Self::observe(&mut self.statement, stmt.id.0);
        match &stmt.kind {
            StmtKind::Block(block) => self.block_seen(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                catch_binding,
            } => {
                if let Some(id) = catch_binding {
                    Self::observe(&mut self.catch, id.0);
                }
                self.block_seen(body);
                for block in catch.iter().chain(finalizer) {
                    self.block_seen(block);
                }
            }
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    Self::observe(&mut self.binding, declaration.binding.id.0);
                }
            }
            StmtKind::ForOf { binding, .. } => Self::observe(&mut self.binding, binding.id.0),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// The identities a copy gave a body of code, for metadata keyed by identities that must follow
/// the copy (the lowering's pending facts): the new functions, and each copied body's bindings
/// and statements by their originals.
#[derive(Default)]
pub struct Copies {
    functions: HashMap<FunctionId, Vec<FunctionId>>,
    bodies: Vec<CopiedBody>,
}

struct CopiedBody {
    origin: FunctionId,
    copy: FunctionId,
    bindings: HashMap<BindingId, BindingId>,
    statements: HashMap<StmtId, StmtId>,
}

impl Copies {
    fn record(
        &mut self,
        origin: FunctionId,
        copy: FunctionId,
        bindings: &HashMap<BindingId, BindingId>,
        statements: &[(StmtId, StmtId)],
    ) {
        self.functions.entry(origin).or_default().push(copy);
        self.bodies.push(CopiedBody {
            origin,
            copy,
            bindings: bindings.clone(),
            statements: statements.iter().copied().collect(),
        });
    }

    pub fn function_copies(&self, origin: FunctionId) -> impl Iterator<Item = FunctionId> + '_ {
        self.functions.get(&origin).into_iter().flatten().copied()
    }

    /// The exact copied function body, not another copy of the same statement or binding.
    fn function_body_copy(&self, origin: FunctionId, copy: FunctionId) -> Option<&CopiedBody> {
        let mut bodies = self
            .bodies
            .iter()
            .filter(|body| body.origin == origin && body.copy == copy);
        let body = bodies.next()?;
        bodies.next().is_none().then_some(body)
    }

    pub fn function_statement_copy(
        &self,
        origin: FunctionId,
        copy: FunctionId,
        statement: StmtId,
    ) -> Option<StmtId> {
        self.function_body_copy(origin, copy)?
            .statements
            .get(&statement)
            .copied()
    }

    pub fn function_binding_copy(
        &self,
        origin: FunctionId,
        copy: FunctionId,
        binding: BindingId,
    ) -> Option<BindingId> {
        self.function_body_copy(origin, copy)?
            .bindings
            .get(&binding)
            .copied()
    }

    pub fn statement_copies(&self, old: StmtId) -> impl Iterator<Item = StmtId> + '_ {
        self.bodies
            .iter()
            .filter_map(move |body| body.statements.get(&old).copied())
    }

    pub fn binding_copies(&self, old: BindingId) -> impl Iterator<Item = BindingId> + '_ {
        self.bodies
            .iter()
            .filter_map(move |body| body.bindings.get(&old).copied())
    }

    pub fn pair_copies(
        &self,
        statement: StmtId,
        binding: BindingId,
    ) -> impl Iterator<Item = (StmtId, BindingId)> + '_ {
        self.bodies.iter().filter_map(move |body| {
            Some((
                *body.statements.get(&statement)?,
                *body.bindings.get(&binding)?,
            ))
        })
    }
}

/// Renames every identity the copy declares, and gives each of its expressions and statements a
/// new one, so that facts keyed by expression stay distinct per body.
pub(super) struct Copier<'a> {
    next: &'a mut Next,
    bindings: HashMap<BindingId, BindingId>,
    catches: HashMap<CatchId, CatchId>,
    preserve_catches: bool,
    expressions: Vec<(ExprId, ExprId)>,
    statements: Vec<(StmtId, StmtId)>,
    failed: Option<&'static str>,
}

impl Copier<'_> {
    fn declare(&mut self, binding: &mut Binding) {
        binding.id = self.fresh(binding.id);
    }
    /// The new identity of `old`, the same one each time: a block reserves its bindings, and the
    /// declaration that follows names the reserved one.
    fn fresh(&mut self, old: BindingId) -> BindingId {
        if let Some(&new) = self.bindings.get(&old) {
            return new;
        }
        match Next::take(&mut self.next.binding) {
            Ok(id) => {
                let new = BindingId(id);
                self.bindings.insert(old, new);
                new
            }
            Err(_) => {
                self.failed = Some("identity overflow");
                old
            }
        }
    }
    fn renamed(&self, id: BindingId) -> BindingId {
        self.bindings.get(&id).copied().unwrap_or(id)
    }
    fn block(&mut self, block: &mut Block) {
        for binding in &mut block.bindings {
            self.declare(binding);
        }
    }
    /// Gives everything `function` declares and contains a new identity.
    fn function(&mut self, function: &mut Function) {
        for parameter in &mut function.parameters {
            parameter.binding = self.fresh(parameter.binding);
        }
        for binding in &mut function.default_locals {
            self.declare(binding);
        }
        self.block(&mut function.body);
        // The call passes every argument after the generic function evaluated the defaults, so
        // the copy must not evaluate them again, unless the call semantics are kept.
        for parameter in &mut function.parameters {
            if let ParameterInit::Default(value) = &mut parameter.initialization {
                if self.preserve_catches {
                    self.expr(value);
                } else {
                    parameter.initialization = ParameterInit::Required;
                }
            }
        }
        for statement in &mut function.body.statements {
            self.stmt(statement);
        }
    }
}

impl VisitMut for Copier<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Local(id) => *id = self.renamed(*id),
            ExprKind::Caught(id) | ExprKind::CaughtIsError(id) if self.preserve_catches => {
                if let Some(new) = self.catches.get(id) {
                    *id = *new;
                } else {
                    self.failed = Some("non-local caught-error expression");
                }
            }
            ExprKind::SetCaughtScalar { binding, .. } => {
                if self.preserve_catches
                    && let Some(&renamed) = self.catches.get(binding)
                {
                    *binding = renamed;
                } else {
                    self.failed = Some("mutable catch binding outside the copied handler");
                }
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => self.failed = Some("async or caught-error expression"),
            _ => {}
        }
        match Next::take(&mut self.next.expression) {
            Ok(id) => {
                self.expressions.push((expr.id, ExprId(id)));
                expr.id = ExprId(id);
            }
            Err(_) => self.failed = Some("identity overflow"),
        }
        visit_mut::walk_expr(self, expr);
    }
    fn place(&mut self, place: &mut Place) {
        if let Place::Local(id) = place {
            *id = self.renamed(*id);
        }
        visit_mut::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        let old = stmt.id;
        match Next::take(&mut self.next.statement) {
            Ok(id) => {
                stmt.id = StmtId(id);
                self.statements.push((old, stmt.id));
            }
            Err(_) => self.failed = Some("identity overflow"),
        }
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                catch_binding,
            } => {
                if let Some(id) = catch_binding {
                    if self.preserve_catches {
                        match Next::take(&mut self.next.catch) {
                            Ok(new) => {
                                let new = CatchId(new);
                                self.catches.insert(*id, new);
                                *id = new;
                            }
                            Err(_) => self.failed = Some("identity overflow"),
                        }
                    } else {
                        self.failed = Some("caught-error binding");
                    }
                }
                self.block(body);
                for block in catch.iter_mut().chain(finalizer) {
                    self.block(block);
                }
            }
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.declare(&mut declaration.binding);
                }
            }
            StmtKind::ForOf { binding, .. } => self.declare(binding.storage_mut()),
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

impl Next {
    pub(super) fn expression_id(&mut self) -> Result<ExprId> {
        Ok(ExprId(Self::take(&mut self.expression)?))
    }
    pub(super) fn catch_id(&mut self) -> Result<u32> {
        Self::take(&mut self.catch)
    }
    pub(super) fn binding_id(&mut self) -> Result<u32> {
        Self::take(&mut self.binding)
    }
    pub fn statement_id(&mut self) -> Result<StmtId> {
        Ok(StmtId(Self::take(&mut self.statement)?))
    }
    pub(super) fn expr(&mut self, kind: ExprKind) -> Result<Expr> {
        Ok(Expr {
            id: ExprId(Self::take(&mut self.expression)?),
            origin: Origin::default(),
            kind,
        })
    }
    pub(super) fn stmt(&mut self, kind: StmtKind) -> Result<Stmt> {
        Ok(Stmt {
            id: StmtId(Self::take(&mut self.statement)?),
            origin: Origin::default(),
            kind,
        })
    }
    pub(super) fn local(&mut self, id: BindingId) -> Result<Expr> {
        self.expr(ExprKind::Local(id))
    }
    fn number(&mut self, value: f64) -> Result<Expr> {
        self.expr(ExprKind::Literal(Literal::Number(value)))
    }
    fn binary(&mut self, operator: BinaryOperator, left: Expr, right: Expr) -> Result<Expr> {
        self.expr(ExprKind::Binary {
            operator,
            left: Box::new(left),
            right: Box::new(right),
        })
    }
    fn logical(&mut self, operator: LogicalOperator, left: Expr, right: Expr) -> Result<Expr> {
        self.expr(ExprKind::Logical {
            operator,
            left: Box::new(left),
            right: Box::new(right),
        })
    }
    /// `(p | 0) === p && (p !== 0 || 1 / p > 0)`: an integer inside Int32 that is not `-0`. `NaN`
    /// and the infinities fail the first operand.
    fn exact(&mut self, parameter: BindingId) -> Result<Expr> {
        let wrapped = self.wrap(parameter)?;
        let same = {
            let p = self.local(parameter)?;
            self.binary(BinaryOperator::StrictEquality, wrapped, p)?
        };
        let nonzero = {
            let p = self.local(parameter)?;
            let zero = self.number(0.0)?;
            self.binary(BinaryOperator::StrictInequality, p, zero)?
        };
        let positive = {
            let one = self.number(1.0)?;
            let p = self.local(parameter)?;
            let inverse = self.binary(BinaryOperator::Division, one, p)?;
            let zero = self.number(0.0)?;
            self.binary(BinaryOperator::GreaterThan, inverse, zero)?
        };
        let not_negative_zero = self.logical(LogicalOperator::Or, nonzero, positive)?;
        self.logical(LogicalOperator::And, same, not_negative_zero)
    }
    /// `p >= -HEADROOM && p < HEADROOM`.
    fn headroom(&mut self, parameter: BindingId) -> Result<Expr> {
        let low = {
            let p = self.local(parameter)?;
            let bound = self.number(-f64::from(HEADROOM))?;
            self.binary(BinaryOperator::GreaterEqualThan, p, bound)?
        };
        let high = {
            let p = self.local(parameter)?;
            let bound = self.number(f64::from(HEADROOM))?;
            self.binary(BinaryOperator::LessThan, p, bound)?
        };
        self.logical(LogicalOperator::And, low, high)
    }
    /// `p | 0`, the Int32 value the guard has shown equal to `p`.
    fn wrap(&mut self, parameter: BindingId) -> Result<Expr> {
        let p = self.local(parameter)?;
        let zero = self.number(0.0)?;
        self.binary(BinaryOperator::BitwiseOR, p, zero)
    }
}

/// Half the Int32 range, where the copy needs headroom. Why not the whole of Int32: a
/// sum or difference of two Int32 values inside the half is an Int32 again, while with a parameter
/// anywhere in Int32 `parameter + step` leaves it, so a cursor started from it and every test of
/// it stay Doubles. A call outside takes the original, whose Double body is exact for every value.
pub const HEADROOM: i32 = 1 << 30;

impl Next {
    /// The first identity of each kind that nothing in `program` names.
    pub fn after(program: &Program) -> Self {
        let mut next = Next::default();
        visit::program(&mut next, program);
        for declaration in &program.modules {
            Self::observe(&mut next.binding, declaration.binding.id.0);
        }
        for function in program.functions.values() {
            next.named_function(function.id);
            for parameter in &function.parameters {
                Next::observe(&mut next.binding, parameter.binding.0);
            }
            for binding in &function.default_locals {
                Next::observe(&mut next.binding, binding.id.0);
            }
            next.block_seen(&function.body);
        }
        next.facts(program);
        next
    }
}

/// A copy of `function` under a new `FunctionId`, with identities of its own for every binding,
/// expression and statement. The copy's parameters are the original's, renamed; a default is not
/// evaluated again, because the caller of a copy passes every argument.
pub(super) fn copy_function(
    program: &mut Program,
    next: &mut Next,
    function: FunctionId,
) -> Result<Function> {
    copy_function_impl(program, next, function, false, None, None)
}

/// A suspendable copy is selected at the original call site, rather than after the
/// original frame initialized its arguments. Retain defaults and local catch bindings.
pub(super) fn copy_sliced_function(
    program: &mut Program,
    next: &mut Next,
    function: FunctionId,
) -> Result<Function> {
    copy_function_impl(program, next, function, true, None, None)
}

/// A sliced copy that takes the identity `reserve_function` handed out.
pub(super) fn copy_sliced_function_as(
    program: &mut Program,
    next: &mut Next,
    function: FunctionId,
    id: FunctionId,
) -> Result<Function> {
    copy_function_impl(program, next, function, true, Some(id), None)
}

/// A sliced copy whose identity changes are also recorded in `copies`.
pub(super) fn copy_sliced_function_as_recorded(
    program: &mut Program,
    next: &mut Next,
    function: FunctionId,
    id: FunctionId,
    copies: &mut Copies,
) -> Result<Function> {
    // Only receiver-specific inherited/static copies use this entry. A
    // raw async body has not yet published a copyable entry/suspension
    // contract. Keep the rejection at that actual selection boundary.
    if program
        .functions
        .get(&function)
        .is_some_and(|function| function.is_async)
    {
        return Err(Unsupported::reject(
            "a selected inherited or static override requires copying an async body whose entry and suspension ownership cannot yet be retained",
        ));
    }
    copy_function_impl(program, next, function, true, Some(id), Some(copies))
}

fn copy_function_impl(
    program: &mut Program,
    next: &mut Next,
    function: FunctionId,
    preserve_call_semantics: bool,
    id: Option<FunctionId>,
    copies: Option<&mut Copies>,
) -> Result<Function> {
    let original = program
        .functions
        .get(&function)
        .ok_or_else(|| anyhow!("copy of an unknown function"))?;
    if original.is_async {
        bail!("copy of an async function");
    }
    let mut copy = original.clone();
    copy.id = match id {
        Some(id) => id,
        None => FunctionId(Next::take(&mut next.function)?),
    };
    let mut copier = Copier {
        next,
        bindings: HashMap::default(),
        catches: HashMap::default(),
        preserve_catches: preserve_call_semantics,
        expressions: Vec::new(),
        statements: Vec::new(),
        failed: None,
    };
    copier.function(&mut copy);
    if let Some(reason) = copier.failed {
        bail!("copy of a function with {reason}");
    }
    let expressions = std::mem::take(&mut copier.expressions);
    for (old, new) in expressions {
        carry_facts(program, old, new);
    }
    carry_function_facts(program, function, copy.id);
    if let Some(copies) = copies {
        copies.record(function, copy.id, &copier.bindings, &copier.statements);
    }
    Ok(copy)
}

/// A copy of `expression` with identities of its own for every binding and expression in it.
pub(super) fn copy_expression(
    program: &mut Program,
    next: &mut Next,
    expression: &Expr,
) -> Result<Expr> {
    let mut copy = expression.clone();
    let mut copier = Copier {
        next,
        bindings: HashMap::default(),
        catches: HashMap::default(),
        preserve_catches: false,
        expressions: Vec::new(),
        statements: Vec::new(),
        failed: None,
    };
    copier.expr(&mut copy);
    if let Some(reason) = copier.failed {
        bail!("copy of an expression with {reason}");
    }
    for (old, new) in std::mem::take(&mut copier.expressions) {
        carry_facts(program, old, new);
    }
    Ok(copy)
}

/// A copy of `statement` with identities of its own for every binding, expression and statement.
pub(super) fn copy_statement(
    program: &mut Program,
    next: &mut Next,
    statement: &Stmt,
) -> Result<Stmt> {
    let mut copy = statement.clone();
    let mut copier = Copier {
        next,
        bindings: HashMap::default(),
        catches: HashMap::default(),
        preserve_catches: false,
        expressions: Vec::new(),
        statements: Vec::new(),
        failed: None,
    };
    copier.stmt(&mut copy);
    if let Some(reason) = copier.failed {
        bail!("copy of a statement with {reason}");
    }
    for (old, new) in std::mem::take(&mut copier.expressions) {
        carry_facts(program, old, new);
    }
    Ok(copy)
}

/// Gives the expression `new`, a copy of `old`, the facts a copied read or call argument needs.
pub(super) fn carry_facts(program: &mut Program, old: ExprId, new: ExprId) {
    if let Some(value) = program.literals.ordinary_constants.get(&old).cloned() {
        program.literals.ordinary_constants.insert(new, value);
    }
    if program.permutation_stores.contains(&old) {
        program.permutation_stores.insert(new);
    }
    if program.absent_exprs.contains(&old) {
        program.absent_exprs.insert(new);
    }
    if program.present_exprs.contains(&old) {
        program.present_exprs.insert(new);
    }
    if program.filled_reads.contains(&old) {
        program.filled_reads.insert(new);
    }
    carry_unity_reads(program, old, new);
    // The copy of a mark is that mark.
    if program.suspensions.contains(&old) {
        program.suspensions.insert(new);
    }
    carry_narrowing_facts(program, old, new);
    if program.asserted_reads.contains(&old) {
        program.asserted_reads.insert(new);
    }
    if let Some(&length) = program.tuple_rows.get(&old) {
        program.tuple_rows.insert(new, length);
    }
    if let Some(&ty) = program.operand_types.get(&old) {
        program.operand_types.insert(new, ty);
    }
    if let Some(&ty) = program.target_types.get(&old) {
        program.target_types.insert(new, ty);
    }
}

/// Gives the function `new`, a copy of `old`, what is known of how its body runs: whether it can
/// yield in the middle of a call, and whether other code runs before it goes on.
fn carry_function_facts(program: &mut Program, old: FunctionId, new: FunctionId) {
    // Why not left to the pass that copies: a caller of a copy that is not listed takes its yield
    // for its return and runs on without the rest of the work.
    if program.sliced_callees.contains(&old) {
        program.sliced_callees.insert(new);
    }
    if program.resumed_functions.contains(&old) {
        program.resumed_functions.insert(new);
    }
}

/// A copy rests on the same narrowings, so it is refused where its original would be.
fn carry_narrowing_facts(program: &mut Program, old: ExprId, new: ExprId) {
    for set in [
        &mut program.literals.call_stores,
        &mut program.literals.relying,
        &mut program.literals.fresh_record_members,
        &mut program.literals.predicate_values,
        &mut program.literals.narrowed_tests,
        &mut program.captured_narrowed_reads,
        &mut program.written_calls,
        &mut program.narrowed_field_reads,
    ] {
        if set.contains(&old) {
            set.insert(new);
        }
    }
    // Why judged in the copy too: it hands the same function what it holds there.
    if let Some(&created) = program.capture_creations.get(&old) {
        program.capture_creations.insert(new, created);
    }
    if let Some(&held) = program.literals.tests.get(&old) {
        program.literals.tests.insert(new, held);
    }
    if let Some(&ty) = program.literals.narrowed_presence.get(&old) {
        program.literals.narrowed_presence.insert(new, ty);
    }
    if let Some(claimed) = program.literals.claimed.get(&old).cloned() {
        program.literals.claimed.insert(new, claimed);
    }
    if let Some(kinds) = program.literals.whole_kind_tests.get(&old).cloned() {
        program.literals.whole_kind_tests.insert(new, kinds);
    }
    if let Some(&ty) = program.tested_types.get(&old) {
        program.tested_types.insert(new, ty);
    }
    if let Some(&reference) = program.read_references.get(&old) {
        program.read_references.insert(new, reference);
    }
}

/// A copy reads what its original reads, and needs the same tests.
fn carry_unity_reads(program: &mut Program, old: ExprId, new: ExprId) {
    if program.unity_reads.contains(&old) {
        program.unity_reads.insert(new);
    }
    if program.captured_unity_reads.contains(&old) {
        program.captured_unity_reads.insert(new);
    }
}

pub fn split(
    program: &mut Program,
    splits: &[Split],
    windows: impl FnOnce(&Program, &[(FunctionId, &[usize])]) -> HashSet<BindingId>,
) -> Result<()> {
    if splits.is_empty() {
        return Ok(());
    }
    let mut next = Next::after(program);
    let mut copies = Vec::new();
    for split in splits {
        let copy = copy_function(program, &mut next, split.function)?;
        copies.push((copy.id, split.parameters.as_slice()));
        program.functions.insert(copy.id, copy);
    }
    let narrow = windows(program, &copies);
    for (split, (id, _)) in splits.iter().zip(copies) {
        let copy = &program.functions[&id];
        let mut guard: Option<Expr> = None;
        let mut arguments = Vec::new();
        let original = &program.functions[&split.function];
        let kind = original.kind;
        let returns_value = matches!(original.return_kind, ReturnKind::Value(_));
        for (index, parameter) in original.parameters.iter().enumerate() {
            if split.parameters.contains(&index) {
                let mut exact = next.exact(parameter.binding)?;
                if narrow.contains(&copy.parameters[index].binding) {
                    let inside = next.headroom(parameter.binding)?;
                    exact = next.logical(LogicalOperator::And, exact, inside)?;
                }
                guard = Some(match guard {
                    Some(previous) => next.logical(LogicalOperator::And, previous, exact)?,
                    None => exact,
                });
                arguments.push(next.wrap(parameter.binding)?);
            } else {
                arguments.push(next.local(parameter.binding)?);
            }
        }
        let guard = guard.ok_or_else(|| anyhow!("entry split without a guarded parameter"))?;
        let call = next.expr(ExprKind::Call {
            target: CallTarget::Project {
                function: copy.id,
                kind,
                shape: None,
            },
            receiver: None,
            arguments,
        })?;
        let yes = if returns_value {
            next.stmt(StmtKind::Return(Some(call)))?
        } else {
            let evaluate = next.stmt(StmtKind::Eval(call))?;
            let leave = next.stmt(StmtKind::Return(None))?;
            next.stmt(StmtKind::Block(Block {
                bindings: Vec::new(),
                statements: vec![evaluate, leave],
            }))?
        };
        let branch = next.stmt(StmtKind::If {
            test: guard,
            yes: Box::new(yes),
            no: None,
        })?;
        program
            .functions
            .get_mut(&split.function)
            .expect("checked above")
            .body
            .statements
            .insert(0, branch);
    }
    Ok(())
}
