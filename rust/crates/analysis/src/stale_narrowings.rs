//! Reads of a union of primitive kinds (`number | string`) that the checker narrowed, where the
//! program may have written the place since the test that narrowed it: the checker keeps a
//! narrowing across a call that assigns a field or a captured variable, so the value may be of
//! another kind than the type says. Where the code that takes such a read can take the whole
//! union (concatenated text, a log line, a condition, a parameter, result, variable, field or
//! array element declared as a union holding every kind of it, `+`), the narrowing is removed, and
//! the operation runs on the kind the value holds, as it does in JavaScript.
//!
//! A read anywhere else keeps its narrowing, which the emitter checks. Where the value may
//! really be of another kind there, the program is refused with the reads that may
//! (`LiteralReads::outdated`): a compiled program throws only where its author wrote it. The
//! driver has the checker type those reads as declared and compiles again.
//!
//! A local declared narrower than the union (`const n: number = v`, `let n: number = 0; n = v`)
//! is declared as the union instead, when every read of it is one that takes the union and
//! every write of it is a declaration or a plain assignment statement. Why only then: any other
//! read or write needs the declared kind, and the local would have to be tested there.
//!
//! A Unity object is the other case of the same walk: it can be destroyed while the function is
//! suspended, so a read typed without `null` needs a test after the last `await` (`destroyed`).
//!
//! The checker also narrows a union place by what is assigned to it, so a place stored from a
//! widened value is stale in turn.
//!
mod changes;

use self::changes::Changes;
use crate::effects;
use crate::hir::{
    visit_mut::{self, VisitMut},
    *,
};
use typeudon_hir::{HashMap, HashSet, MixedKinds, Unsupported};

pub fn widen(program: &mut Program) -> Result<(), Unsupported> {
    let mut facts = Facts::default();
    facts.collect(program);
    if !facts.any_narrowing
        && program.unity_reads.is_empty()
        && program.literals.relying.is_empty()
        && program.literals.predicate_values.is_empty()
        && changes::partial(program).is_empty()
    {
        return Ok(());
    }
    let writes = effects::Analysis::of(program);
    let signatures = program
        .functions
        .iter()
        .map(|(&id, function)| {
            let parameters = function.parameters.iter().map(|p| p.ty).collect();
            (id, parameters)
        })
        .collect();
    let changes = Changes::of(program, &writes, &facts, &signatures);
    let mut widener = Widener {
        facts,
        writes: &writes,
        changes: &changes,
        signatures,
        operands: program.operand_types.clone(),
        function: None,
        result: None,
        widened: HashMap::default(),
        taken: Vec::new(),
    };
    widener.declare_locals(program);
    widener.walk(program);
    // What is taken as the whole union relies on no narrowing, so a test run checks none.
    for read in widener
        .taken
        .iter()
        .chain(widener.widened.values().flatten())
        .chain(&changes.unwrapped)
    {
        program.literals.claimed.remove(read);
    }
    changes::refuse(program, &widener)
}

impl Widener<'_> {
    /// Declares as the union each local that receives a stale value and only ever goes where
    /// the union is taken.
    fn declare_locals(&mut self, program: &mut Program) {
        let mut candidates = self.candidates(program);
        if candidates.is_empty() {
            return;
        }
        // Why the whole program: a use the walk does not reach must count against the local.
        let mut uses = Uses::default();
        visit_mut::program(&mut uses, program);
        candidates.retain(|binding, _| {
            uses.writes.get(binding) == uses.assignment_statements.get(binding)
        });
        // Why a trial on a copy: whether a read takes the union is what the walk itself
        // answers, so it runs with every candidate declared as the union. Why repeated: a
        // local that was taken only by another candidate is not when that one is dropped.
        loop {
            let mut trial = Widener {
                facts: self.facts.clone(),
                writes: self.writes,
                changes: self.changes,
                signatures: self.signatures.clone(),
                operands: self.operands.clone(),
                function: None,
                result: None,
                widened: HashMap::default(),
                taken: Vec::new(),
            };
            let mut copy = program.clone();
            trial.declare(&mut copy, &candidates);
            trial.walk(&mut copy);
            let known = candidates.len();
            candidates.retain(|binding, _| {
                trial.widened.get(binding).map_or(0, HashSet::len)
                    == uses.reads.get(binding).copied().unwrap_or(0)
            });
            if candidates.len() == known {
                break;
            }
        }
        self.declare(program, &candidates);
    }

    /// The locals declared narrower than a union whose value they are given, directly or
    /// through another of them.
    fn candidates(&mut self, program: &mut Program) -> HashMap<BindingId, ValueType> {
        let mut sources = Sources {
            widener: self,
            declared: HashMap::default(),
            found: HashMap::default(),
            copies: Vec::new(),
        };
        for function in program.functions.values_mut() {
            sources.widener.function = Some(function.id);
            for value in function.parameter_defaults_mut() {
                sources.expr(value);
            }
            for statement in &mut function.body.statements {
                sources.stmt(statement);
            }
        }
        let Sources {
            declared,
            mut found,
            copies,
            ..
        } = sources;
        loop {
            let known = found.len();
            for (target, source) in &copies {
                if let Some(&ty) = found.get(source)
                    && declared.contains_key(target)
                {
                    found.insert(*target, ty);
                }
            }
            if found.len() == known {
                return found;
            }
        }
    }

    fn declare(&mut self, program: &mut Program, locals: &HashMap<BindingId, ValueType>) {
        for (&binding, &ty) in locals {
            self.facts.bindings.insert(binding, ty);
            self.widened.insert(binding, HashSet::default());
        }
        let mut declare = Declare(locals);
        for function in program.functions.values_mut() {
            declare.bindings(&mut function.body.bindings);
            for value in function.parameter_defaults_mut() {
                declare.expr(value);
            }
            for statement in &mut function.body.statements {
                declare.stmt(statement);
            }
        }
    }

    fn walk(&mut self, program: &mut Program) {
        // The initialisers of the module variables, which run before any function.
        self.function = None;
        self.declarations(&mut program.modules);
        for declaration in &mut program.modules {
            self.expr(&mut declaration.initializer);
        }
        for function in program.functions.values_mut() {
            self.function = Some(function.id);
            self.result = match function.return_kind {
                ReturnKind::Value(ty) => Some(ty),
                ReturnKind::Void => None,
            };
            for value in function.parameter_defaults_mut() {
                self.expr(value);
            }
            for statement in &mut function.body.statements {
                self.stmt(statement);
            }
        }
    }
}

#[derive(Clone, Default)]
struct Facts {
    any_narrowing: bool,
    has_catch: bool,
    /// The declared type of every variable and parameter.
    bindings: HashMap<BindingId, ValueType>,
    /// The declared type of every field of a layout and of the behaviour.
    fields: HashMap<FieldId, ValueType>,
    /// The function each local is declared in.
    declared_in: HashMap<BindingId, Option<FunctionId>>,
    /// The locals declared in a body, which are no parameters.
    body_locals: HashSet<BindingId>,
    /// The locals that a function other than the one declaring them assigns (a closure).
    assigned_elsewhere: HashSet<BindingId>,
    /// The module variables that something assigns; no code changes the others.
    assigned_modules: HashSet<BindingId>,
    /// The functions, getters among them, that may return `null` or `undefined`.
    nullable_returns: HashMap<FunctionId, ValueType>,
    /// The functions declared to return a union of primitive kinds.
    union_returns: HashMap<FunctionId, ValueType>,
    /// The declared types of the fields of each record layout.
    layouts: HashMap<ShapeId, Vec<Option<ValueType>>>,
}

impl Facts {
    /// The type a variable, a field or an element of one is declared as.
    fn declared(&self, place: &Expr) -> Option<ValueType> {
        match &place.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.bindings.get(binding).copied()
            }
            ExprKind::Get {
                target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                ..
            } => self.fields.get(field).copied(),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                match self.declared(array)?.payload {
                    Some(PayloadKind::Array(element)) => Some(element.value_type()),
                    _ => None,
                }
            }
            ExprKind::MixedNarrow { value, .. } => self.declared(value),
            _ => None,
        }
    }

    fn collect(&mut self, program: &mut Program) {
        for field in &program.fields {
            self.fields.insert(field.identity, field.ty);
        }
        for (&shape, fields) in &program.objects.shapes {
            self.layouts.insert(
                shape,
                fields
                    .iter()
                    .map(|field| match field {
                        ReadyField::Scalar(field) => Some(field.ty),
                        ReadyField::ConstructedValue { ty, .. } => Some(*ty),
                        ReadyField::Object(_) => None,
                    })
                    .collect(),
            );
            for field in fields {
                match field {
                    ReadyField::Scalar(field) => {
                        self.fields.insert(field.identity, field.ty);
                    }
                    ReadyField::ConstructedValue { identity, ty, .. } => {
                        self.fields.insert(*identity, *ty);
                    }
                    ReadyField::Object(_) => {}
                }
            }
        }
        for declaration in &program.modules {
            self.bindings
                .insert(declaration.binding.id, declaration.binding.declared);
        }
        let mut assigned: Vec<(BindingId, Option<FunctionId>)> = Vec::new();
        let mut inventory = Inventory {
            facts: self,
            function: None,
            assigned: &mut assigned,
        };
        for declaration in &mut program.modules {
            inventory.expr(&mut declaration.initializer);
        }
        for function in program.functions.values_mut() {
            inventory.function = Some(function.id);
            if let ReturnKind::Value(ty) = function.return_kind
                && ty.nullable()
            {
                inventory.facts.nullable_returns.insert(function.id, ty);
            }
            if let ReturnKind::Value(ty) = function.return_kind
                && matches!(ty.payload, Some(PayloadKind::Mixed(_)))
            {
                inventory.facts.union_returns.insert(function.id, ty);
            }
            for parameter in &function.parameters {
                inventory.declare(parameter.binding, parameter.ty);
            }
            for binding in &function.default_locals {
                inventory.local(binding);
            }
            for field in function.object_fields.iter().flatten() {
                inventory.facts.fields.insert(field.identity, field.ty);
            }
            for value in function.parameter_defaults_mut() {
                inventory.expr(value);
            }
            inventory.block(&mut function.body);
        }
        for (binding, function) in assigned {
            if self.declared_in.get(&binding) != Some(&function) {
                self.assigned_elsewhere.insert(binding);
            }
        }
    }
}

struct Inventory<'a> {
    facts: &'a mut Facts,
    function: Option<FunctionId>,
    assigned: &'a mut Vec<(BindingId, Option<FunctionId>)>,
}

impl Inventory<'_> {
    fn declare(&mut self, binding: BindingId, ty: ValueType) {
        self.facts.bindings.insert(binding, ty);
        self.facts.declared_in.insert(binding, self.function);
    }

    fn local(&mut self, binding: &Binding) {
        self.declare(binding.id, binding.declared);
        self.facts.body_locals.insert(binding.id);
    }

    fn block(&mut self, block: &mut Block) {
        for binding in &block.bindings {
            self.local(binding);
        }
        for statement in &mut block.statements {
            self.stmt(statement);
        }
    }
}

impl VisitMut for Inventory<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        self.facts.any_narrowing |= expr.narrowed_value().is_some();
        match &expr.kind {
            // An element is read as the union although the checker may have narrowed it, so
            // the number beside it may have been made text for a string it does not hold.
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } if (is_element(left) && right.implicit_addition_number().is_some())
                || (is_element(right) && left.implicit_addition_number().is_some()) =>
            {
                self.facts.any_narrowing = true
            }
            ExprKind::Assign {
                target: Place::Local(binding),
                ..
            }
            | ExprKind::Update {
                target: Place::Local(binding),
                ..
            } => self.assigned.push((*binding, self.function)),
            ExprKind::Assign {
                target: Place::Module(binding),
                ..
            }
            | ExprKind::Update {
                target: Place::Module(binding),
                ..
            } => {
                self.facts.assigned_modules.insert(*binding);
            }
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => return self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                self.facts.has_catch |= catch.is_some();
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(block);
                }
                return;
            }
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.local(&declaration.binding);
                }
            }
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.local(&declaration.binding);
                }
            }
            StmtKind::ForOf { binding, .. } => self.local(binding),
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

struct Widener<'w> {
    facts: Facts,
    writes: &'w effects::Analysis,
    changes: &'w Changes,
    signatures: HashMap<FunctionId, Vec<ValueType>>,
    /// The checker's type of each operand of `+`.
    operands: HashMap<ExprId, ValueType>,
    /// The function being walked.
    function: Option<FunctionId>,
    result: Option<ValueType>,
    /// The locals declared as a union here, with their reads that take it. Why the reads and
    /// not a count: a read below several `+` is visited more than once.
    widened: HashMap<BindingId, HashSet<ExprId>>,
    /// The reads whose narrowing this took off.
    taken: Vec<ExprId>,
}

/// What the locals declared as a number or a string are given.
struct Sources<'a, 'w> {
    widener: &'a mut Widener<'w>,
    declared: HashMap<BindingId, ValueType>,
    /// The locals given a stale value, with the union it is of.
    found: HashMap<BindingId, ValueType>,
    /// `(target, source)` of each local given the value of another.
    copies: Vec<(BindingId, BindingId)>,
}

impl Sources<'_, '_> {
    fn source(&mut self, target: BindingId, value: &Expr) {
        let Some(&declared) = self.declared.get(&target) else {
            return;
        };
        match &value.kind {
            ExprKind::Local(source) => self.copies.push((target, *source)),
            ExprKind::MixedNarrow { value, to } if *to == declared => {
                if let Some(ty) = self.widener.stale(value)
                    && is_number_or_string(ty)
                {
                    self.found.insert(target, ty);
                }
            }
            // A narrowed element gives its union without a wrapper.
            ExprKind::Index(typeudon_hir::IndexRead { array, .. })
                if self.widener.changes.unwrapped.contains(&value.id) =>
            {
                if let Some(ty) = self.widener.element_union(array)
                    && is_number_or_string(ty)
                {
                    self.found.insert(target, ty);
                }
            }
            // A tuple position the checker narrowed gives its union without a wrapper.
            ExprKind::Get {
                target: FieldTarget::Object { field, .. },
                ..
            } if self.widener.changes.unwrapped.contains(&value.id) => {
                if let Some(&ty) = self.widener.facts.fields.get(field)
                    && is_number_or_string(ty)
                {
                    self.found.insert(target, ty);
                }
            }
            _ => {}
        }
    }
}

impl VisitMut for Sources<'_, '_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                for Declaration {
                    binding,
                    initializer,
                } in declarations
                {
                    if [ScalarKind::Number, ScalarKind::String]
                        .into_iter()
                        .any(|kind| binding.declared == ValueType::plain(kind))
                    {
                        self.declared.insert(binding.id, binding.declared);
                        self.source(binding.id, initializer);
                    }
                }
            }
            StmtKind::Eval(Expr {
                kind:
                    ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target: Place::Local(binding),
                        value,
                    },
                ..
            }) => self.source(*binding, value),
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

/// How each variable is read and written.
#[derive(Default)]
struct Uses {
    reads: HashMap<BindingId, usize>,
    writes: HashMap<BindingId, usize>,
    /// The writes that are a plain assignment whose value nothing reads.
    assignment_statements: HashMap<BindingId, usize>,
}

impl VisitMut for Uses {
    fn expr(&mut self, expr: &mut Expr) {
        match &expr.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                *self.reads.entry(*binding).or_default() += 1;
            }
            ExprKind::Assign {
                target: Place::Local(binding),
                ..
            }
            | ExprKind::Update {
                target: Place::Local(binding),
                ..
            } => *self.writes.entry(*binding).or_default() += 1,
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        if let StmtKind::Eval(Expr {
            kind:
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target: Place::Local(binding),
                    ..
                },
            ..
        }) = &stmt.kind
        {
            *self.assignment_statements.entry(*binding).or_default() += 1;
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

/// Rewrites the declared type of the given bindings.
struct Declare<'a>(&'a HashMap<BindingId, ValueType>);

impl Declare<'_> {
    fn binding(&self, binding: &mut Binding) {
        if let Some(&ty) = self.0.get(&binding.id) {
            binding.declared = ty;
        }
    }

    fn bindings(&self, bindings: &mut [Binding]) {
        for binding in bindings {
            self.binding(binding);
        }
    }
}

impl VisitMut for Declare<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => self.bindings(&mut block.bindings),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.bindings(&mut block.bindings);
                }
            }
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.binding(&mut declaration.binding);
                }
            }
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

/// Whether an assignment puts its right-hand value in the place as it is. A logical one does
/// so only on one of its paths, which is enough for the place to hold it.
fn stores_value(operator: AssignmentOperator) -> bool {
    matches!(
        operator,
        AssignmentOperator::Assign
            | AssignmentOperator::LogicalAnd
            | AssignmentOperator::LogicalOr
            | AssignmentOperator::LogicalNullish
    )
}

/// A read of an element, or a `+=` of one, whose value is what the element holds.
fn is_element(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::Index(_)
            | ExprKind::Assign {
                operator: AssignmentOperator::Addition,
                target: Place::Index { .. },
                ..
            }
    )
}

/// A present `number | string`, the union `+` is emitted for.
fn is_number_or_string(ty: ValueType) -> bool {
    MixedKinds::pair(ScalarKind::Number, ScalarKind::String)
        .is_some_and(|kinds| ty == ValueType::mixed(kinds))
}

/// An expression whose value is a string whatever its operands hold.
fn is_text(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::Literal(Literal::String(_))
            | ExprKind::Template { .. }
            | ExprKind::NumberText { .. }
    ) && expr.implicit_addition_number().is_none()
}

/// Whether `expr` is a string whatever its operands hold, a sum with a string included.
fn always_text(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            operator: BinaryOperator::Addition,
            left,
            right,
        } => always_text(left) || always_text(right),
        _ => is_text(expr),
    }
}

impl Widener<'_> {
    /// The declared type of a place read, when the program may have changed it since a test
    /// or an assignment narrowed it.
    fn stale(&self, read: &Expr) -> Option<ValueType> {
        self.changes.changed(read)?;
        match &read.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.facts.bindings.get(binding).copied()
            }
            ExprKind::Get {
                target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                ..
            } => self.facts.fields.get(field).copied(),
            // A getter's read is a call by now.
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } if arguments.is_empty() => self.facts.union_returns.get(function).copied(),
            _ => None,
        }
    }

    /// `expr` is taken by code that accepts any kind of `kinds`, or any kind at all for none.
    /// Whether a narrowing below it was removed.
    fn accept(&mut self, expr: &mut Expr, kinds: Option<MixedKinds>) -> bool {
        self.take(expr, kinds, false)
    }

    /// `accept` for code that writes the value as text, which writes an absent one too.
    fn accept_text(&mut self, expr: &mut Expr) -> bool {
        self.take(expr, None, true)
    }

    /// `absent` is whether that code also takes a value that is `null` or `undefined`.
    fn take(&mut self, expr: &mut Expr, kinds: Option<MixedKinds>, absent: bool) -> bool {
        match &mut expr.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                // A widened local may hold either kind, so both have to be taken.
                let takes_both = kinds.is_none_or(|kinds| {
                    kinds.contains(ScalarKind::Number) && kinds.contains(ScalarKind::String)
                });
                if takes_both && let Some(taken) = self.widened.get_mut(binding) {
                    taken.insert(expr.id);
                    // A place stored from it is stale in turn.
                    return true;
                }
                false
            }
            ExprKind::MixedNarrow { value, .. } => {
                // Why not an absent value elsewhere than in text: a method of it throws, and `+`
                // of it with a number is arithmetic the dispatch does not do.
                // Why the kinds: the union the place is declared as may hold more than the one
                // the value goes to, which the narrowing had excluded.
                let fits = |ty: ValueType| match ty.payload {
                    Some(PayloadKind::Mixed(held)) => {
                        (absent || !ty.nullable())
                            && kinds.is_none_or(|kinds| held.kinds().all(|k| kinds.contains(k)))
                    }
                    _ => false,
                };
                if self.stale(value).is_some_and(fits) {
                    let inner = std::mem::replace(&mut value.kind, ExprKind::This);
                    self.taken.push(value.id);
                    expr.id = value.id;
                    expr.kind = inner;
                    return true;
                }
                false
            }
            // `??` and `?:` hand an operand's value on to whatever takes their own, as the
            // chain `a?.b ?? c` does, and as `yields_unwrapped` follows them for elements.
            ExprKind::Conditional { yes, no, .. } => {
                self.take(yes, kinds, absent) | self.take(no, kinds, absent)
            }
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => self.take(left, kinds, absent) | self.take(right, kinds, absent),
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => {
                // A string operand makes the sum a string whatever the other one holds.
                let number_or_string = kinds.is_none_or(|kinds| {
                    kinds.contains(ScalarKind::Number) && kinds.contains(ScalarKind::String)
                });
                if right.implicit_addition_number().is_some() && self.stale_text(left) {
                    number_or_string && self.add_numbers_again(right, left, kinds)
                } else if left.implicit_addition_number().is_some() && self.stale_text(right) {
                    number_or_string && self.add_numbers_again(left, right, kinds)
                } else if self.is_string(left) {
                    self.accept_text(right)
                } else if self.is_string(right) {
                    self.accept_text(left)
                } else if number_or_string && self.adds_numbers(left) && self.adds_numbers(right) {
                    self.accept(left, kinds) | self.accept(right, kinds)
                } else {
                    false
                }
            }
            // A place stored from it is stale in turn: the checker narrowed the place to the
            // kind it took the element to have.
            _ => self.yields_unwrapped(expr),
        }
    }

    /// Whether the value of `expr` may be a narrowed element read.
    fn yields_unwrapped(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Index(_) => self.changes.unwrapped.contains(&expr.id),
            // A tuple position may itself be stored from such a value.
            ExprKind::Get { .. } => self.changes.unwrapped.contains(&expr.id),
            ExprKind::Conditional { yes, no, .. } => {
                self.yields_unwrapped(yes) || self.yields_unwrapped(no)
            }
            ExprKind::Logical { left, right, .. } => {
                self.yields_unwrapped(left) || self.yields_unwrapped(right)
            }
            ExprKind::Assign {
                operator, value, ..
            } if stores_value(*operator) => self.yields_unwrapped(value),
            _ => false,
        }
    }

    /// Whether `expr`, an operand of a `+` the checker typed as numeric, still adds when the
    /// narrowings below it are removed: the union it may then give holds a number or a string.
    fn adds_numbers(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::MixedNarrow { value, to } => {
                // The dispatch accepts either kind. One operand may still
                // be narrowed even when another must be widened.
                (*to == ValueType::plain(ScalarKind::Number)
                    || *to == ValueType::plain(ScalarKind::String))
                    && self.stale(value).is_none_or(is_number_or_string)
            }
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => self.adds_numbers(left) && self.adds_numbers(right),
            // Why: the dispatch adds each kind to the other operand, and a number has no sum
            // with a boolean, for one.
            _ => self.operands.get(&expr.id).is_none_or(|ty| {
                matches!(
                    ty.payload,
                    None | Some(PayloadKind::Mixed(_))
                        | Some(PayloadKind::Scalar(ScalarKind::Number | ScalarKind::String))
                )
            }),
        }
    }

    /// Whether the checker's `string` for `expr` may be a number where it runs: a stale
    /// narrowing, a local declared as the union here, an element (read as the union it is), or
    /// a sum that is a string only through one of these.
    fn stale_text(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::MixedNarrow { value, to } => {
                *to == ValueType::plain(ScalarKind::String)
                    && self.stale(value).is_some_and(is_number_or_string)
            }
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.widened.contains_key(binding)
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                self.element_union(array).is_some_and(is_number_or_string)
            }
            // Its value is what the place holds after the sum, of either kind.
            ExprKind::Assign {
                operator: AssignmentOperator::Addition,
                target,
                ..
            } => self.union_place(target).is_some(),
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => {
                !is_text(left)
                    && !is_text(right)
                    && (self.stale_text(left) || self.stale_text(right))
            }
            _ => false,
        }
    }

    /// Makes the sum of `number`, converted to text for the string `stale` may not be, and
    /// `stale` the sum of the values they hold, for code that takes a number or a string.
    fn add_numbers_again(
        &mut self,
        number: &mut Expr,
        stale: &mut Expr,
        kinds: Option<MixedKinds>,
    ) -> bool {
        // Why an element or a `+=` needs nothing removed: its value is the union already.
        if !self.accept(stale, kinds)
            && !matches!(stale.kind, ExprKind::Index(_) | ExprKind::Assign { .. })
        {
            return false;
        }
        self.unwrap_number_text(number, kinds);
        true
    }

    fn accept_stored(&mut self, ty: Option<ValueType>, value: &mut Expr) -> bool {
        match ty.and_then(|ty| ty.payload) {
            Some(PayloadKind::Mixed(kinds)) => self.accept(value, Some(kinds)),
            _ => false,
        }
    }

    /// An expression only tested for truth, which `&&` and `||` pass on to their operands.
    fn test(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Logical {
                operator: LogicalOperator::And | LogicalOperator::Or,
                left,
                right,
            } => {
                self.test(left);
                self.test(right);
            }
            _ => {
                self.accept(expr, None);
            }
        }
    }

    /// The union the elements of the array `array` are declared as.
    fn element_union(&self, array: &Expr) -> Option<ValueType> {
        match self.facts.declared(array)?.payload {
            Some(PayloadKind::Array(ArrayElementKind::Mixed(kinds))) => {
                Some(ValueType::mixed(kinds))
            }
            _ => None,
        }
    }

    /// The kinds of a place declared as a `number | string` that a `+=` writes.
    fn union_place(&self, target: &Place) -> Option<MixedKinds> {
        let held = match target {
            Place::Index { array, .. } => self.element_union(array),
            Place::Field {
                target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                ..
            } => self.facts.fields.get(field).copied(),
            _ => None,
        }?;
        match held.payload {
            Some(PayloadKind::Mixed(kinds)) if is_number_or_string(held) => Some(kinds),
            _ => None,
        }
    }

    /// `target += value`: where the place holds a `number | string`, the two are added by the
    /// kinds they hold, so the value need not be what the checker narrowed it to.
    fn add_to_place(&mut self, target: &Place, value: &mut Expr) {
        if let Some(kinds) = self.union_place(target) {
            self.accept(value, Some(kinds));
        }
    }

    /// Takes the conversion to text off the operand of a `+`, so that the number is added.
    fn unwrap_number_text(&mut self, number: &mut Expr, kinds: Option<MixedKinds>) {
        if let ExprKind::NumberText { value, .. } = &mut number.kind {
            let inner = std::mem::replace(&mut value.kind, ExprKind::This);
            number.id = value.id;
            number.kind = inner;
            // It may be a stale number itself.
            self.accept(number, kinds);
        }
    }

    /// Whether `expr` is a string where it runs, so that a sum with it is text whatever the
    /// other operand holds. Why a list of forms: the checker's `string` for any other may stand
    /// for a number, as for an element or a `+=` of one.
    fn is_string(&self, expr: &Expr) -> bool {
        if always_text(expr) {
            return true;
        }
        match &expr.kind {
            ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::Get { .. }
            | ExprKind::Call { .. } => {
                self.operands.get(&expr.id) == Some(&ValueType::plain(ScalarKind::String))
                    && !self.stale_text(expr)
            }
            ExprKind::MixedNarrow { value, to } => {
                *to == ValueType::plain(ScalarKind::String) && self.stale(value).is_none()
            }
            _ => false,
        }
    }

    fn arguments(&mut self, function: FunctionId, arguments: &mut [Expr]) {
        if let Some(parameters) = self.signatures.get(&function) {
            let types = parameters.clone();
            for (argument, ty) in arguments.iter_mut().zip(types) {
                self.accept_stored(Some(ty), argument);
            }
        }
    }

    fn declarations(&mut self, declarations: &mut [Declaration]) {
        for declaration in declarations {
            let declared = declaration.binding.declared;
            self.accept_stored(Some(declared), &mut declaration.initializer);
        }
    }
}

impl VisitMut for Widener<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        // Outer first: a sum judges its operands before they change.
        match &mut expr.kind {
            ExprKind::NumberText { value, .. }
            | ExprKind::Unary {
                operator: UnaryOperator::Typeof,
                argument: value,
            } => {
                self.accept(value, None);
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => self.test(argument),
            ExprKind::Conditional { test, .. } => self.test(test),
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => {
                if self.is_string(left) {
                    self.accept_text(right);
                } else if self.is_string(right) {
                    self.accept_text(left);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::DebugLog(_) | HostCall::ConsoleLog(_)),
                arguments,
                ..
            } => {
                for argument in arguments {
                    self.accept_text(argument);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPush),
                receiver: Some(receiver),
                arguments,
            } => {
                let element = self.element_union(receiver);
                for argument in arguments {
                    self.accept_stored(element, argument);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } => self.arguments(*function, arguments),
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => self.arguments(*function, arguments),
            ExprKind::Array { element, items } => {
                let stored = match *element {
                    ArrayElementKind::Mixed(kinds) => Some(ValueType::mixed(kinds)),
                    _ => None,
                };
                for item in items {
                    match item {
                        ArrayItem::Element(value) => {
                            if let Some(element) = stored {
                                self.accept_stored(Some(element), value);
                            }
                        }
                        ArrayItem::Spread(_) => {}
                        ArrayItem::Guarded { test, value, .. } => {
                            self.test(test);
                            if let Some(element) = stored {
                                self.accept_stored(Some(element), value);
                            }
                        }
                    }
                }
            }
            ExprKind::Record { fields, .. } => {
                for item in fields {
                    if let RecordItem::Field(field, value) = item {
                        let ty = self.facts.fields.get(field).copied();
                        self.accept_stored(ty, value);
                    }
                }
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Addition,
                target,
                value,
            } => self.add_to_place(target, value),
            ExprKind::Assign {
                operator,
                target,
                value,
            } if stores_value(*operator) => {
                let ty = match target {
                    Place::Local(binding) | Place::Module(binding) => {
                        self.facts.bindings.get(binding)
                    }
                    Place::Field {
                        target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                        ..
                    } => self.facts.fields.get(field),
                    Place::Index { array, .. } => {
                        let element = self.element_union(array);
                        self.accept_stored(element, value);
                        None
                    }
                    _ => None,
                };
                let ty = ty.copied();
                self.accept_stored(ty, value);
            }
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Declare(declarations) => self.declarations(declarations),
            StmtKind::If { test, .. }
            | StmtKind::While { test, .. }
            | StmtKind::DoWhile { test, .. } => self.test(test),
            StmtKind::For { init, test, .. } => {
                if let Some(ForInit::Declarations(declarations)) = init {
                    self.declarations(declarations);
                }
                if let Some(test) = test {
                    self.test(test);
                }
            }
            StmtKind::Return(Some(value)) => {
                let ty = self.result;
                self.accept_stored(ty, value);
            }
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}
