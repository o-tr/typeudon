//! Joins adjacent byte reads of one `Uint8Array` into the wider reads the target provides.
//!
//! A value built from consecutive bytes is recognized by the arithmetic that combines them,
//! whatever the spelling: bytes may be read in one expression, held in locals, combined in
//! twos, threes or fours, or assembled in either byte order. The shared effect query decides
//! whether anything can write the array between the reads; bounds come from the shared element
//! presence query. When both prove the reads undisturbed and inside the array, the first read
//! loads the whole little-endian chunk and the value is assembled from it without the element
//! reads.
use super::*;
use analysis::effects;
use std::collections::BTreeMap;
use typeudon_externs::KnownExtern;
use typeudon_hir::actions::{reads_storage, same_storage};
use typeudon_hir::flow::{self, Repeated};
use typeudon_hir::literals::integer_literal;

#[derive(Clone)]
struct ReadInfo {
    read: ExprId,
    array: Expr,
    index: Expr,
    base: Option<Expr>,
}

#[derive(Clone)]
struct Term {
    shift: u32,
    read: ReadInfo,
}

#[derive(Clone)]
struct Bytes {
    terms: BTreeMap<i64, Term>,
    used_locals: HashSet<BindingId>,
    /// The values the expression can produce, for the signed word the joined read yields.
    range: (i64, i64),
}

#[derive(Clone)]
enum Sym {
    Other,
    Const(i64),
    Bytes(Bytes),
}

struct LocalDef {
    binding: BindingId,
    statement: StmtId,
    initializer: ExprId,
}

struct Analyzer<'f, 'p> {
    facts: &'f ProgramFacts<'p>,
    function: FunctionId,
    syms: HashMap<ExprId, Sym>,
    parents: HashMap<ExprId, ExprId>,
    locals: HashMap<BindingId, LocalDef>,
}

pub(super) struct Plan {
    pub(super) id: usize,
    pub(super) anchor_root: bool,
    pub(super) array: Expr,
    pub(super) index: Expr,
    pub(super) third_index: Option<Expr>,
    pub(super) span: usize,
    pub(super) shifts: Vec<u32>,
}

#[derive(Clone, Copy)]
pub(super) struct InitializerAction {
    pub(super) plan: usize,
    pub(super) anchor: bool,
}

#[derive(Default)]
pub(super) struct Analysis {
    plans: Vec<Plan>,
    roots: HashMap<ExprId, usize>,
    initializers: HashMap<ExprId, InitializerAction>,
}

impl Analysis {
    pub(super) fn root(&self, id: ExprId) -> Option<&Plan> {
        self.roots.get(&id).map(|&plan| &self.plans[plan])
    }
    pub(super) fn initializer(&self, id: ExprId) -> Option<InitializerAction> {
        self.initializers.get(&id).copied()
    }
    pub(super) fn plan(&self, id: usize) -> &Plan {
        &self.plans[id]
    }
}

pub(super) fn analyze(facts: &ProgramFacts<'_>) -> Analysis {
    let mut analysis = Analysis::default();
    let mut effects: Option<effects::Analysis> = None;
    let mut functions: Vec<FunctionId> = facts.index.program().functions.keys().copied().collect();
    functions.sort_unstable();
    for function in functions {
        let Some(body) = facts
            .index
            .program()
            .functions
            .get(&function)
            .map(|function| &function.body)
        else {
            continue;
        };
        let mut analyzer = Analyzer {
            facts,
            function,
            syms: HashMap::default(),
            parents: HashMap::default(),
            locals: HashMap::default(),
        };
        let mut env = HashMap::default();
        analyzer.block(body, &mut env);
        analyzer.finish(&mut analysis, &mut effects);
    }
    analysis
}

impl<'f, 'p> Analyzer<'f, 'p> {
    fn block(&mut self, block: &Block, env: &mut Env) {
        for statement in &block.statements {
            self.statement(statement, env);
        }
    }

    fn statement(&mut self, statement: &Stmt, env: &mut Env) {
        match &statement.kind {
            StmtKind::Block(block) => {
                let mut inner = env.clone();
                self.block(block, &mut inner);
            }
            StmtKind::Declare(declarations) => {
                let single = declarations.len() == 1;
                for declaration in declarations {
                    let sym = self.expr_sym(&declaration.initializer, env);
                    if single {
                        self.declaration(statement.id, declaration, sym, env);
                    }
                }
            }
            StmtKind::Eval(value) | StmtKind::Throw(value) => {
                self.expr_sym(value, env);
            }
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    self.expr_sym(value, env);
                }
            }
            StmtKind::If { test, yes, no } => {
                self.expr_sym(test, env);
                let mut yes_env = env.clone();
                self.statement(yes, &mut yes_env);
                if let Some(no) = no {
                    let mut no_env = env.clone();
                    self.statement(no, &mut no_env);
                }
            }
            StmtKind::While { test, body } => {
                self.expr_sym(test, env);
                let mut body_env = env.clone();
                self.statement(body, &mut body_env);
            }
            StmtKind::DoWhile { body, test } => {
                let mut body_env = env.clone();
                self.statement(body, &mut body_env);
                self.expr_sym(test, env);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                let mut inner = env.clone();
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(declarations) => {
                            for declaration in declarations {
                                self.expr_sym(&declaration.initializer, &inner);
                            }
                        }
                        ForInit::Expression(value) => {
                            self.expr_sym(value, &inner);
                        }
                    }
                }
                if let Some(test) = test {
                    self.expr_sym(test, &inner);
                }
                self.statement(body, &mut inner);
                if let Some(update) = update {
                    self.expr_sym(update, &inner);
                }
            }
            StmtKind::ForOf { iterable, body, .. } => {
                self.expr_sym(iterable, env);
                let mut inner = env.clone();
                self.statement(body, &mut inner);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr_sym(discriminant, env);
                for case in cases {
                    if let Some(test) = &case.test {
                        self.expr_sym(test, env);
                    }
                    let mut inner = env.clone();
                    for statement in &case.body {
                        self.statement(statement, &mut inner);
                    }
                }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                let mut body_env = env.clone();
                self.block(body, &mut body_env);
                if let Some(catch) = catch {
                    let mut catch_env = env.clone();
                    self.block(catch, &mut catch_env);
                }
                if let Some(finalizer) = finalizer {
                    let mut final_env = env.clone();
                    self.block(finalizer, &mut final_env);
                }
            }
            StmtKind::Empty | StmtKind::Break | StmtKind::Continue => {}
        }
    }

    fn declaration(
        &mut self,
        statement: StmtId,
        declaration: &Declaration,
        sym: Sym,
        env: &mut Env,
    ) {
        let binding = declaration.binding.id;
        let eligible = self
            .facts
            .index
            .sole_local_initialization(binding, declaration.initializer.id, self.function)
            .is_some();
        if eligible
            && let Sym::Bytes(bytes) = &sym
            && bytes.terms.len() == 1
            && bytes.used_locals.is_empty()
        {
            env.insert(binding, sym.clone());
            self.locals.insert(
                binding,
                LocalDef {
                    binding,
                    statement,
                    initializer: declaration.initializer.id,
                },
            );
            return;
        }
        env.remove(&binding);
    }

    fn child(&mut self, child: &Expr, parent: ExprId, env: &Env) -> Sym {
        self.parents.insert(child.id, parent);
        self.expr_sym(child, env)
    }

    fn children_other(&mut self, expr: &Expr, env: &Env) {
        visit::for_each_expr_child(expr, |child| match child {
            visit::Child::Expr(child) => {
                self.child(child, expr.id, env);
            }
            // A reaction body runs later in its own unit; it is not part of this evaluation.
            visit::Child::Stmt(_) => {}
            visit::Child::Place(place) => self.place_children(place, expr.id, env),
        });
    }

    fn place_children(&mut self, place: &Place, owner: ExprId, env: &Env) {
        visit::for_each_place_child(place, |child| match child {
            visit::Child::Expr(child) => {
                self.child(child, owner, env);
            }
            visit::Child::Stmt(statement) => {
                let mut inner = env.clone();
                self.statement(statement, &mut inner);
            }
            visit::Child::Place(place) => self.place_children(place, owner, env),
        });
    }

    fn expr_sym(&mut self, expr: &Expr, env: &Env) -> Sym {
        let sym = match &expr.kind {
            ExprKind::Literal(_) => integer_literal(expr).map_or(Sym::Other, Sym::Const),
            ExprKind::Local(binding) => match env.get(binding) {
                Some(Sym::Bytes(bytes)) => {
                    let mut bytes = bytes.clone();
                    bytes.used_locals.insert(*binding);
                    Sym::Bytes(bytes)
                }
                Some(Sym::Const(value)) => Sym::Const(*value),
                _ => Sym::Other,
            },
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let left_sym = self.child(left, expr.id, env);
                let right_sym = self.child(right, expr.id, env);
                self.binary(*operator, left_sym, right_sym)
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                let left_sym = self.child(left, expr.id, env);
                let right_sym = self.child(right, expr.id, env);
                if *operator == LogicalOperator::Coalesce && matches!(right_sym, Sym::Const(0)) {
                    left_sym
                } else {
                    Sym::Other
                }
            }
            ExprKind::Index(index) => {
                let array_sym = self.child(&index.array, expr.id, env);
                let index_sym = self.child(&index.index, expr.id, env);
                let _ = (array_sym, index_sym);
                self.byte_read(expr, &index.array, &index.index)
            }
            ExprKind::Await(argument) => {
                self.child(argument, expr.id, env);
                Sym::Other
            }
            ExprKind::PromiseThen { promise, .. } => {
                self.child(promise, expr.id, env);
                Sym::Other
            }
            ExprKind::Caught(_) | ExprKind::CaughtIsError(_) | ExprKind::This => Sym::Other,
            ExprKind::SetCaughtScalar { value, .. }
            | ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::ViewIs { value, .. }
            | ExprKind::MixedNarrow { value, .. }
            | ExprKind::NumberText { value, .. }
            | ExprKind::Unary {
                argument: value, ..
            } => {
                self.child(value, expr.id, env);
                Sym::Other
            }
            ExprKind::Module(_) => Sym::Other,
            ExprKind::Conditional { test, yes, no } => {
                self.child(test, expr.id, env);
                self.child(yes, expr.id, env);
                self.child(no, expr.id, env);
                Sym::Other
            }
            ExprKind::Assign { target, value, .. } => {
                self.place_children(target, expr.id, env);
                self.child(value, expr.id, env);
                Sym::Other
            }
            ExprKind::Update { target, .. } => {
                self.place_children(target, expr.id, env);
                Sym::Other
            }
            ExprKind::Call {
                receiver,
                arguments,
                ..
            } => {
                if let Some(receiver) = receiver {
                    self.child(receiver, expr.id, env);
                }
                for argument in arguments {
                    self.child(argument, expr.id, env);
                }
                Sym::Other
            }
            ExprKind::New { arguments, .. } => {
                for argument in arguments {
                    self.child(argument, expr.id, env);
                }
                Sym::Other
            }
            ExprKind::Get { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => {
                self.children_other(expr, env);
                Sym::Other
            }
        };
        self.syms.insert(expr.id, sym.clone());
        sym
    }

    fn binary(&self, operator: BinaryOperator, left: Sym, right: Sym) -> Sym {
        if operator == BinaryOperator::ShiftLeft {
            let (Sym::Bytes(bytes), Sym::Const(shift)) = (left, right) else {
                return Sym::Other;
            };
            return if (0..=24).contains(&shift) {
                shift_bytes(bytes, shift as u32)
            } else {
                Sym::Other
            };
        }
        if operator == BinaryOperator::Multiplication {
            let (bytes, factor) = match (left, right) {
                (Sym::Bytes(bytes), Sym::Const(factor))
                | (Sym::Const(factor), Sym::Bytes(bytes)) => (bytes, factor),
                _ => return Sym::Other,
            };
            if factor <= 0 || factor > (1 << 24) || !(factor as u64).is_power_of_two() {
                return Sym::Other;
            }
            return multiply_bytes(bytes, factor as u64);
        }
        if operator != BinaryOperator::BitwiseOR && operator != BinaryOperator::Addition {
            return Sym::Other;
        }
        let (Sym::Bytes(left), Sym::Bytes(right)) = (left, right) else {
            return Sym::Other;
        };
        if left.terms.len() + right.terms.len() > 4 {
            return Sym::Other;
        }
        let added = (
            left.range.0.saturating_add(right.range.0),
            left.range.1.saturating_add(right.range.1),
        );
        let mut merged = left;
        for (offset, term) in right.terms {
            if merged.terms.contains_key(&offset) {
                return Sym::Other;
            }
            merged.terms.insert(offset, term);
        }
        merged.used_locals.extend(right.used_locals);
        merged.range = if operator == BinaryOperator::BitwiseOR {
            pattern_range(&merged.terms)
        } else {
            added
        };
        Sym::Bytes(merged)
    }

    fn byte_read(&self, expr: &Expr, array: &Expr, index: &Expr) -> Sym {
        let Some(ty) = self.facts.expr_types().semantic(array.id) else {
            return Sym::Other;
        };
        if ty != ValueType::typed_array(TypedArrayKind::Uint8) || !reads_storage(array) {
            return Sym::Other;
        }
        let Some((base, offset)) = split_index(index) else {
            return Sym::Other;
        };
        let mut terms = BTreeMap::new();
        terms.insert(
            offset,
            Term {
                shift: 0,
                read: ReadInfo {
                    read: expr.id,
                    array: array.clone(),
                    index: index.clone(),
                    base,
                },
            },
        );
        Sym::Bytes(Bytes {
            terms,
            used_locals: HashSet::default(),
            range: (0, 255),
        })
    }

    fn finish(&mut self, analysis: &mut Analysis, effects: &mut Option<effects::Analysis>) {
        let mut candidates: Vec<(ExprId, Bytes)> = self
            .syms
            .iter()
            .filter_map(|(&id, sym)| match sym {
                Sym::Bytes(bytes) if bytes.terms.len() >= 2 => Some((id, bytes.clone())),
                _ => None,
            })
            .collect();
        candidates.sort_unstable_by_key(|(id, _)| *id);
        for (root, bytes) in candidates {
            if self.absorbed(root) {
                continue;
            }
            self.plan(root, &bytes, analysis, effects);
        }
    }

    fn absorbed(&self, root: ExprId) -> bool {
        let mut current = self.parents.get(&root).copied();
        while let Some(parent) = current {
            if let Some(Sym::Bytes(bytes)) = self.syms.get(&parent)
                && group_shape(bytes).is_some()
            {
                return true;
            }
            current = self.parents.get(&parent).copied();
        }
        false
    }

    fn plan(
        &mut self,
        root: ExprId,
        bytes: &Bytes,
        analysis: &mut Analysis,
        effect_analysis: &mut Option<effects::Analysis>,
    ) {
        let Some((shifts, span)) = group_shape(bytes) else {
            return;
        };
        if bytes.range.0 < i64::from(i32::MIN) || bytes.range.1 > i64::from(i32::MAX) {
            return;
        }
        let mut terms: Vec<(i64, &Term)> = bytes
            .terms
            .iter()
            .map(|(&offset, term)| (offset, term))
            .collect();
        terms.sort_unstable_by_key(|(offset, _)| *offset);
        let first = &terms[0].1.read;
        let array = first.array.clone();
        let base = first.base.clone();
        let index_expr = first.index.clone();
        if base.as_ref().is_some_and(|base| !reads_storage(base)) {
            return;
        }
        let mut reads = Vec::new();
        for (offset, term) in &terms {
            let read = &term.read;
            if !same_storage(&array, &read.array) {
                return;
            }
            match (&base, &read.base) {
                (None, None) => {}
                (Some(left), Some(right)) if same_storage(left, right) => {}
                _ => return,
            }
            reads.push((*offset, read));
        }
        let index = &self.facts.index;
        let effects = effect_analysis
            .get_or_insert_with(|| effects::Analysis::new(self.facts.index.program(), index));
        if index
            .order_evaluations(self.function, &mut reads, |(_, read)| read.read)
            .is_none()
        {
            return;
        }
        let (anchor_offset, anchor) = reads[0];
        let earliest = anchor.read;
        let latest = reads[reads.len() - 1].1.read;
        if effects.array_written_between(index, self.function, &array, earliest, latest) {
            return;
        }
        if !effects.expression_preserved_between(index, self.function, earliest, latest, &array) {
            return;
        }
        if let Some(base) = &base
            && !effects.expression_preserved_between(index, self.function, earliest, latest, base)
        {
            return;
        }
        for (_, read) in &reads {
            if !effects.expression_preserved_between(
                index,
                self.function,
                earliest,
                latest,
                &read.index,
            ) {
                return;
            }
        }
        // The joined load is emitted at the first read's place. Every byte of the chunk must be
        // present there, asked of the shared element-presence proof at that program point for
        // each offset relative to this read's index; a read's own place cannot prove an earlier
        // offset. `expression_preserved_between` above keeps the base and indices unchanged
        // through the later reads, so these offsets are the same values at the load.
        let presence = self
            .facts
            .element_presence(self.facts.index.program().arrays_may_shrink);
        for (offset, _) in &reads {
            let Some(delta) = offset.checked_sub(anchor_offset) else {
                return;
            };
            if !presence.typed_index_read_at(
                Some(self.function),
                &anchor.array,
                &anchor.index,
                delta,
            ) {
                return;
            }
        }
        let root_span = index.expr_span(root);
        if root_span.is_unknown() || self.facts.suspension.after(index, self.function, root) {
            return;
        }
        let mut eliminated = Vec::new();
        for &binding in &bytes.used_locals {
            let Some(def) = self.locals.get(&binding) else {
                return;
            };
            if index.repeated().iter().any(|repeat| match repeat {
                Repeated::Binding(id) => *id == def.binding,
                Repeated::Stmt(id) => *id == def.statement,
                Repeated::Expr(id) => *id == def.initializer || *id == root,
            }) {
                return;
            }
            let mentions = index.mentions(binding);
            if mentions.reads.is_empty()
                || !mentions.reads.iter().all(|read| {
                    !matches!(read.role, flow::Role::Captured)
                        && root_span.encloses(index.expr_span(read.expr))
                })
            {
                return;
            }
            eliminated.push(def);
        }
        let anchor_root = root_span.encloses(index.expr_span(earliest));
        let anchor_initializer = if anchor_root {
            None
        } else {
            let found: Vec<ExprId> = eliminated
                .iter()
                .filter(|def| {
                    index
                        .expr_span(def.initializer)
                        .encloses(index.expr_span(earliest))
                })
                .map(|def| def.initializer)
                .collect();
            if found.len() != 1 {
                return;
            }
            Some(found[0])
        };
        if analysis.roots.contains_key(&root) {
            return;
        }
        if eliminated
            .iter()
            .any(|def| analysis.initializers.contains_key(&def.initializer))
        {
            return;
        }
        let plan_id = analysis.plans.len();
        let third_index = (span == 3)
            .then(|| terms.get(2).map(|(_, term)| term.read.index.clone()))
            .flatten();
        analysis.plans.push(Plan {
            id: plan_id,
            anchor_root,
            array,
            index: index_expr,
            third_index,
            span,
            shifts,
        });
        analysis.roots.insert(root, plan_id);
        for def in eliminated {
            analysis.initializers.insert(
                def.initializer,
                InitializerAction {
                    plan: plan_id,
                    anchor: anchor_initializer == Some(def.initializer),
                },
            );
        }
    }
}

type Env = HashMap<BindingId, Sym>;

fn group_shape(bytes: &Bytes) -> Option<(Vec<u32>, usize)> {
    if !(2..=4).contains(&bytes.terms.len()) {
        return None;
    }
    let offsets: Vec<i64> = bytes.terms.keys().copied().collect();
    let min = *offsets.first()?;
    let max = *offsets.last()?;
    let span = usize::try_from(max.checked_sub(min)? + 1).ok()?;
    if span != bytes.terms.len() {
        return None;
    }
    let mut shifts = Vec::with_capacity(span);
    let mut seen = vec![false; span];
    for offset in min..=max {
        let shift = bytes.terms.get(&offset)?.shift;
        if shift % 8 != 0 {
            return None;
        }
        let lane = usize::try_from(shift / 8).ok()?;
        if lane >= span || seen[lane] {
            return None;
        }
        seen[lane] = true;
        shifts.push(shift);
    }
    Some((shifts, span))
}

/// The signed word range of a bit pattern whose byte terms occupy distinct lanes.
fn pattern_range(terms: &BTreeMap<i64, Term>) -> (i64, i64) {
    let mut seen = 0u32;
    let mut top = false;
    let mut lower = 0i64;
    for term in terms.values() {
        if term.shift % 8 != 0 || term.shift > 24 {
            return (i64::from(i32::MIN), i64::from(i32::MAX));
        }
        let lane = 1u32 << (term.shift / 8);
        if seen & lane != 0 {
            return (i64::from(i32::MIN), i64::from(i32::MAX));
        }
        seen |= lane;
        if term.shift == 24 {
            top = true;
        } else {
            lower += 255i64 << term.shift;
        }
    }
    if top {
        (i64::from(i32::MIN), (127i64 << 24) + lower)
    } else {
        (0, lower)
    }
}

fn shift_bytes(mut bytes: Bytes, shift: u32) -> Sym {
    for term in bytes.terms.values_mut() {
        term.shift += shift;
        if term.shift > 24 {
            return Sym::Other;
        }
    }
    bytes.range = pattern_range(&bytes.terms);
    Sym::Bytes(bytes)
}

fn multiply_bytes(mut bytes: Bytes, factor: u64) -> Sym {
    let shift = factor.trailing_zeros();
    for term in bytes.terms.values_mut() {
        term.shift += shift;
        if term.shift > 24 {
            return Sym::Other;
        }
    }
    let factor = factor as i64;
    bytes.range = (
        bytes.range.0.saturating_mul(factor),
        bytes.range.1.saturating_mul(factor),
    );
    Sym::Bytes(bytes)
}

fn split_index(expr: &Expr) -> Option<(Option<Expr>, i64)> {
    if let Some(value) = integer_literal(expr) {
        return Some((None, value));
    }
    match &expr.kind {
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            if *operator == BinaryOperator::Addition {
                if let Some(value) = integer_literal(right) {
                    let (base, offset) = split_index(left)?;
                    return Some((base, offset.checked_add(value)?));
                }
                if let Some(value) = integer_literal(left) {
                    let (base, offset) = split_index(right)?;
                    return Some((base, offset.checked_add(value)?));
                }
                return None;
            }
            if *operator == BinaryOperator::Subtraction {
                let value = integer_literal(right)?;
                let (base, offset) = split_index(left)?;
                return Some((base, offset.checked_sub(value)?));
            }
            None
        }
        ExprKind::Local(_) | ExprKind::Module(_) | ExprKind::This | ExprKind::Get { .. } => {
            Some((Some(expr.clone()), 0))
        }
        ExprKind::Await(_)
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
        | ExprKind::Unary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => None,
    }
}

impl Emitter<'_> {
    pub(super) fn emit_byte_word(&mut self, plan: &Plan) -> Result<ScalarValue> {
        let raw = if plan.anchor_root {
            let raw = self.load_byte_word(plan)?;
            self.byte_word_values.insert(plan.id, raw);
            raw
        } else if let Some(&raw) = self.byte_word_values.get(&plan.id) {
            raw
        } else {
            bail!("a joined byte read reached its value before its first read");
        };
        let value = self.assemble_byte_word(plan, raw);
        Ok(self.int32_number(value))
    }

    pub(super) fn load_byte_word(&mut self, plan: &Plan) -> Result<integer::Int32Value> {
        let value = self.expression(&plan.array)?;
        if value.ty != ValueType::typed_array(TypedArrayKind::Uint8) {
            bail!("joined byte read requires a present Uint8Array");
        }
        let index_value = self.expression(&plan.index)?.plain()?;
        let index = self.bounded_int32(index_value);
        let array =
            self.native_array_argument(value, ValueType::typed_array(TypedArrayKind::Uint8))?;
        match plan.span {
            2 => {
                let word = self.integer_slot("SystemUInt16", "0".into());
                self.abi_extern(
                    KnownExtern::BitConverterToUInt16.signature(),
                    &[array, index.0],
                    word,
                );
                let wide = self.int32_temporary();
                self.abi_extern(KnownExtern::WordToInt.signature(), &[word], wide.0);
                Ok(wide)
            }
            3 => {
                let word = self.integer_slot("SystemUInt16", "0".into());
                self.abi_extern(
                    KnownExtern::BitConverterToUInt16.signature(),
                    &[array, index.0],
                    word,
                );
                let low = self.int32_temporary();
                self.abi_extern(KnownExtern::WordToInt.signature(), &[word], low.0);
                let third = plan
                    .third_index
                    .as_ref()
                    .ok_or_else(|| anyhow::anyhow!("a three-byte load names its third byte"))?;
                let third_index = self.expression(third)?.plain()?;
                let third_index = self.bounded_int32(third_index);
                let byte = self.allocate(ValueType::plain(ScalarKind::UdonByte));
                self.abi_extern(
                    KnownExtern::ByteGet.signature(),
                    &[array, third_index.0],
                    byte.slot(),
                );
                let high = self.int32_temporary();
                self.abi_extern(KnownExtern::ByteToInt.signature(), &[byte.slot()], high.0);
                let sixteen = self.int32_literal(16);
                let high = self.int32_op("LeftShift", high, sixteen);
                Ok(self.int32_op("LogicalOr", low, high))
            }
            4 => {
                let wide = self.int32_temporary();
                self.abi_extern(
                    KnownExtern::BitConverterToInt32.signature(),
                    &[array, index.0],
                    wide.0,
                );
                Ok(wide)
            }
            _ => bail!("joined byte read has an unsupported width"),
        }
    }

    fn assemble_byte_word(&mut self, plan: &Plan, raw: integer::Int32Value) -> integer::Int32Value {
        if plan
            .shifts
            .iter()
            .enumerate()
            .all(|(lane, &shift)| shift == 8 * lane as u32)
        {
            return raw;
        }
        let mut result: Option<integer::Int32Value> = None;
        for (lane, &shift) in plan.shifts.iter().enumerate() {
            let bits = 8 * lane as i32;
            let lane_value = if bits == 0 {
                raw
            } else {
                let count = self.int32_literal(bits);
                self.int32_op("RightShift", raw, count)
            };
            let mask = self.int32_literal(0xFF);
            let byte = self.int32_op("LogicalAnd", lane_value, mask);
            let placed = if shift == 0 {
                byte
            } else {
                let count = self.int32_literal(shift as i32);
                self.int32_op("LeftShift", byte, count)
            };
            result = Some(match result {
                None => placed,
                Some(combined) => self.int32_op("LogicalOr", combined, placed),
            });
        }
        result.expect("a joined byte read has at least two lanes")
    }
}
