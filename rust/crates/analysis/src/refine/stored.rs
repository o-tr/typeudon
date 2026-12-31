//! The walk as the array stores ask it. Why a mode: the walk leaves unknown every read it has no
//! fact of, and counting those would give most arrays sparse storage. So here the declared type
//! of a binding, field or return bounds what the walk found (a store of an unproven `undefined`
//! where the type excludes it is refused by the backend), and an element read is named apart from
//! other absence.
use super::{EntryInputs, Presence, Slot, Walk};
use crate::hir::*;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::write::Change;
use typeudon_hir::{HashMap, HashSet, flow};

#[derive(Clone, Copy)]
pub(super) struct Mode<'p> {
    pub(super) program: &'p Program,
    /// The reads of a binding that a proof found defined.
    present: &'p HashSet<ExprId>,
    /// The reads an initialization prefix proof places inside their array.
    prefixes: &'p HashSet<ExprId>,
}

/// How an expression may be `undefined`.
#[derive(Default)]
pub(super) struct Handed {
    /// Whatever the arrays it is read from hold.
    stored: bool,
    /// As one of these element reads, if its array lacks the element.
    elements: Vec<ExprId>,
    /// As what one of these bindings was given, where no test has ruled that out since.
    bindings: Vec<BindingId>,
}

/// What a value about to be stored may lack.
#[derive(Default)]
pub(crate) struct Stores {
    handed: HashMap<ExprId, Handed>,
    /// The array and index of each element read that `handed` names.
    reads: HashMap<ExprId, (Expr, Expr)>,
    /// What each binding is given. Why the type of the binding does not bound it: it leaves
    /// `undefined` out of an element the array lacks.
    given: HashMap<BindingId, Vec<Given>>,
    parameters: HashSet<BindingId>,
}

enum Given {
    /// The value an initializer or an assignment stores.
    Value(ExprId),
    /// An element of the array a `for...of` walks, if the array lacks it.
    Element(Expr),
}

struct Givens(HashMap<BindingId, Vec<Given>>);

impl Givens {
    fn give(&mut self, binding: BindingId, given: Given) {
        self.0.entry(binding).or_default().push(given);
    }
    fn declare(&mut self, declaration: &Declaration) {
        let value = Given::Value(declaration.initializer.id);
        self.give(declaration.binding.id, value);
    }
}

impl Visit for Givens {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations.iter().for_each(|d| self.declare(d)),
            StmtKind::ForOf {
                binding, iterable, ..
            } => self.give(binding.id, Given::Element(iterable.clone())),
            StmtKind::Block(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        if let Some(write) = expr.write() {
            // What an operator computes from the old value is never `undefined`.
            let value = match write.change {
                Change::Replace(value) | Change::Logical(_, value) => Some(value),
                Change::Combine(..) => None,
            };
            match write.target {
                Place::Local(binding) | Place::Module(binding) => {
                    if let Some(value) = value {
                        self.give(*binding, Given::Value(value.id));
                    }
                }
                Place::Field { .. } | Place::Index { .. } => {}
            }
        }
        visit::walk_expr(self, expr);
    }
}

/// What a value may lack.
pub(crate) struct Absence<'e> {
    /// It may be `undefined`, whatever the arrays it is read from hold.
    pub(crate) stored: bool,
    /// The element reads it may be, as (array, index): `undefined` if the array lacks it. A
    /// `for...of` names no index.
    pub(crate) elements: Vec<(&'e Expr, Option<&'e Expr>)>,
}

impl Stores {
    pub(crate) fn of(
        answers: &flow::Answers<'_>,
        present: &HashSet<ExprId>,
        prefixes: &HashSet<ExprId>,
    ) -> Self {
        let program = answers.program();
        let inputs = EntryInputs {
            stores: Some(Mode {
                program,
                present,
                prefixes,
            }),
            ..EntryInputs::default()
        };
        let exhaustive = crate::element_values::exhaustive_switches(answers);
        let analysis = super::solve(program, false, None, inputs, &exhaustive.0);
        let mut givens = Givens(HashMap::default());
        program.modules.iter().for_each(|d| givens.declare(d));
        visit::program(&mut givens, program);
        Self {
            handed: analysis.handed,
            reads: analysis.element_reads,
            given: givens.0,
            parameters: program
                .functions
                .values()
                .flat_map(|function| &function.parameters)
                .map(|parameter| parameter.binding)
                .collect(),
        }
    }

    /// Whether `value` may be `undefined` other than as an element its array lacks, and which
    /// elements it may be. A value the walk did not reach may be anything.
    pub(crate) fn absence(&self, value: &Expr) -> Absence<'_> {
        let Some(handed) = self.handed.get(&value.id) else {
            return Absence {
                stored: true,
                elements: Vec::new(),
            };
        };
        let mut stored = handed.stored;
        let mut ids = handed.elements.clone();
        let mut iterated = Vec::new();
        let mut pending = handed.bindings.clone();
        let mut seen: HashSet<BindingId> = HashSet::default();
        while let Some(binding) = pending.pop() {
            if !seen.insert(binding) {
                continue;
            }
            let Some(givens) = self.given.get(&binding) else {
                // A parameter is given at a call, which the backend refuses for a value that may
                // be `undefined` where the type excludes it. Anything else with nothing recorded,
                // such as a caught value, may be anything.
                stored |= !self.parameters.contains(&binding);
                continue;
            };
            for given in givens {
                match given {
                    Given::Value(value) => {
                        if let Some(handed) = self.handed.get(value) {
                            stored |= handed.stored;
                            ids.extend(&handed.elements);
                            pending.extend(&handed.bindings);
                        }
                    }
                    Given::Element(array) => iterated.push(array),
                }
            }
        }
        ids.sort_unstable();
        ids.dedup();
        let elements = ids
            .iter()
            .map(|id| {
                let (array, index) = &self.reads[id];
                (array, Some(index))
            })
            .chain(iterated.into_iter().map(|array| (array, None)))
            .collect();
        Absence { stored, elements }
    }
}

impl Walk<'_> {
    /// Records how `expression` may be `undefined`, given what the walk found it to be.
    pub(super) fn hand_on(&mut self, expression: &Expr, presence: Presence) {
        let Some(mode) = self.stores else {
            return;
        };
        let mut handed = Handed::default();
        if !mode.prefixes.contains(&expression.id) {
            self.compose(mode, expression, presence, &mut handed);
        }
        let entry = self.analysis.handed.entry(expression.id).or_default();
        entry.stored |= handed.stored;
        entry.elements.extend(handed.elements);
        entry.bindings.extend(handed.bindings);
        entry.bindings.sort_unstable();
        entry.bindings.dedup();
        entry.elements.sort_unstable();
        entry.elements.dedup();
    }

    fn compose(
        &mut self,
        mode: Mode<'_>,
        expression: &Expr,
        presence: Presence,
        handed: &mut Handed,
    ) {
        let typed = mode.program.absent_exprs.contains(&expression.id);
        let absent = presence.allows(Presence::UNDEFINED);
        let include = |walk: &Self, handed: &mut Handed, operand: &Expr| {
            let Some(operand) = walk.analysis.handed.get(&operand.id) else {
                handed.stored = true;
                return;
            };
            handed.stored |= operand.stored;
            handed.elements.extend(&operand.elements);
            handed.bindings.extend(&operand.bindings);
        };
        // A narrowing hands the value on as it is, `undefined` included.
        if let Some(value) = expression.narrowed_value() {
            include(self, handed, value);
            handed.stored |= typed;
            return;
        }
        match &expression.kind {
            ExprKind::Literal(Literal::Undefined)
            | ExprKind::Unary {
                operator: UnaryOperator::Void,
                ..
            }
            // `pop` and `shift` read `undefined` from an empty array.
            | ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPop | HostCall::ArrayShift),
                ..
            } => handed.stored = true,
            // Why the checker's narrowed type wins over the declared one: the stored value is the
            // reference at this place, which a guard (`if (!t) return;`) has already narrowed.
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                let declared = self.types.get(binding).is_some_and(|ty| ty.undefined);
                // A flow certificate for this exact read can rule out undefined even
                // when the checker's opaque operand still admits it. It says nothing
                // about null, and a frontend type tag alone is not that certificate.
                let proved_defined = mode.present.contains(&expression.id);
                let present = proved_defined || mode.program.present_exprs.contains(&expression.id);
                handed.stored = typed && !proved_defined || declared && absent && !present;
                // The checker can mark a binding present from the element type of what it was
                // given alone, also where the declared type admits `undefined`. Only a flow
                // proof rules out a missing element behind that binding.
                if !proved_defined && absent {
                    handed.bindings.push(*binding);
                }
            }
            ExprKind::Get { target, .. } => {
                let declared = Slot::of(*target)
                    .and_then(|slot| self.field_types.get(&slot))
                    .is_some_and(|ty| ty.undefined);
                handed.stored = typed || declared && absent;
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                let declared = match &mode.program.functions[function].return_kind {
                    ReturnKind::Value(ty) => ty.undefined,
                    ReturnKind::Void => false,
                };
                handed.stored = typed || declared && absent;
            }
            // A guarded or tested element is answered by its fact; any other is absent where
            // its array lacks it.
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                if presence == Presence::ALL {
                    handed.stored = typed;
                    handed.elements.push(expression.id);
                    self.analysis
                        .element_reads
                        .entry(expression.id)
                        .or_insert_with(|| ((**array).clone(), (**index).clone()));
                } else {
                    handed.stored = absent;
                }
            }
            ExprKind::Await(value) => {
                include(self, handed, value);
                handed.stored |= typed;
            }
            // An assignment is worth the value it stores, except `&&=`, which yields its target
            // unchanged when that is falsy. `+=` and the like yield a converted, present value.
            ExprKind::Assign {
                operator, value, ..
            } if *operator == AssignmentOperator::Assign
                || operator.to_logical_operator().is_some() =>
            {
                include(self, handed, value);
                handed.stored |= typed
                    || *operator == AssignmentOperator::LogicalAnd
                        && self
                            .analysis
                            .targets
                            .get(&expression.id)
                            .is_none_or(|place| place.allows(Presence::UNDEFINED));
            }
            ExprKind::Conditional { yes, no, .. } => {
                include(self, handed, yes);
                include(self, handed, no);
                handed.stored |= typed;
            }
            // `a ?? b` and `a || b` yield `b` whenever `a` is absent or falsy; `a && b` yields a
            // falsy `a` itself, which can be `undefined`.
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                if *operator == LogicalOperator::And {
                    include(self, handed, left);
                }
                include(self, handed, right);
                handed.stored |= typed;
            }
            // None of these hands on an operand that may be absent: what one is by its own
            // type, the checker's set says.
            ExprKind::Call {
                target: CallTarget::Host(_),
                ..
            }
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::This
            | ExprKind::Literal(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => handed.stored = typed,
        }
    }
}
