//! Actual normal primitive results of computed producers. This query is not
//! an absence or return contract merely because the checker assigned a type
//! to the expression. The existing escaping-effect walk separately judges all
//! evaluation, including an implicit exception before the explicit throw.
use super::Kinds;
use crate::hir::{self, *};
use std::cell::{OnceCell, RefCell};
use typeudon_hir::{definitions::Definitions, operators};

pub(super) struct Computed<'a> {
    program: &'a Program,
    definitions: Definitions<'a>,
    declared: OnceCell<operators::Declared>,
    returns: OnceCell<HashMap<FunctionId, hir::completion_flow::ReturnSources<'a>>>,
    parameters: OnceCell<HashMap<BindingId, Vec<&'a Expr>>>,
    results: RefCell<HashMap<ExprId, Option<ValueType>>>,
}

#[derive(Default)]
struct Seen {
    bindings: HashSet<BindingId>,
    functions: HashSet<FunctionId>,
}

impl<'a> Computed<'a> {
    pub(super) fn new(program: &'a Program) -> Self {
        Self {
            program,
            definitions: Definitions::of(program),
            declared: OnceCell::new(),
            returns: OnceCell::new(),
            parameters: OnceCell::new(),
            results: RefCell::new(HashMap::default()),
        }
    }

    pub(super) fn definition(&self, binding: BindingId) -> Option<&'a Declaration> {
        self.definitions.declaration(binding)
    }

    pub(super) fn result(&self, value: &Expr) -> Option<ValueType> {
        if let Some(answer) = self.results.borrow().get(&value.id).copied() {
            return answer;
        }
        let answer = self.domain(value, &mut Seen::default());
        self.results.borrow_mut().insert(value.id, answer);
        answer
    }

    fn ordinary(ty: ValueType) -> Option<ValueType> {
        Kinds::from_type(ty).filter(|k| k.0 != 0).map(|_| ty)
    }

    /// The declared physical scalar kind is an operand premise, not a proof
    /// of its presence or that a producer returns that kind. Unless actually
    /// defined here, both absences must remain possible at a read.
    fn operand(&self, value: &Expr, seen: &mut Seen) -> Option<ValueType> {
        self.domain(value, seen).or_else(|| {
            let ty = self
                .declared
                .get_or_init(|| operators::Declared::of(self.program))
                .get(value.direct_local()?)?;
            Self::ordinary(ty).map(|ty| ValueType {
                null: true,
                undefined: true,
                ..ty
            })
        })
    }

    fn direct_return(&self, function: FunctionId, seen: &mut Seen) -> Option<ValueType> {
        let returned = self
            .returns
            .get_or_init(|| hir::completion_flow::direct_return_sources(self.program))
            .get(&function)?;
        if !seen.functions.insert(function) {
            return None;
        }
        let result = self.join_sources(&returned.values, returned.undefined, seen);
        seen.functions.remove(&function);
        result
    }

    fn join_sources(
        &self,
        values: &[&Expr],
        undefined: bool,
        seen: &mut Seen,
    ) -> Option<ValueType> {
        let mut joined = undefined.then_some(ValueType::UNDEFINED);
        for value in values {
            let value = self.domain(value, seen)?;
            joined = Some(match joined {
                Some(previous) => previous.join(value).ok()?,
                None => value,
            });
        }
        Self::ordinary(joined?)
    }

    fn parameter(&self, binding: BindingId, seen: &mut Seen) -> Option<ValueType> {
        let sources = self
            .parameters
            .get_or_init(|| hir::completion_flow::direct_parameter_sources(self.program))
            .get(&binding)?;
        self.join_sources(sources, false, seen)
    }

    fn domain(&self, expr: &Expr, seen: &mut Seen) -> Option<ValueType> {
        use ScalarKind as S;
        let ty = match &expr.kind {
            ExprKind::Literal(Literal::Unset(_)) => None,
            ExprKind::Literal(literal) => Some(literal.value_type()),
            ExprKind::Local(binding) => {
                if !seen.bindings.insert(*binding) {
                    return None;
                }
                let ty = self
                    .definitions
                    .declaration(*binding)
                    .and_then(|definition| self.domain(&definition.initializer, seen))
                    .or_else(|| self.parameter(*binding, seen));
                seen.bindings.remove(binding);
                ty
            }
            ExprKind::Unary { operator, argument } => {
                let input = self.operand(argument, seen);
                operators::unary_fault_free(*operator, || input, || input.is_some())
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let left_ty = self.operand(left, seen);
                let right_ty = self.operand(right, seen);
                operators::binary_fault_free(
                    *operator,
                    operators::Operand {
                        expr: left,
                        ty: left_ty,
                    },
                    operators::Operand {
                        expr: right,
                        ty: right_ty,
                    },
                    &|_| false,
                    &|_| false,
                )
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.domain(yes, seen)?.join(self.domain(no, seen)?).ok()
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                let left = self.operand(left, seen)?;
                let right = self.operand(right, seen)?;
                if *operator == LogicalOperator::Coalesce {
                    left.nullish_result(right).ok()
                } else {
                    // Retaining both input domains is safe even without the
                    // path-specific truthiness of the selected result.
                    left.join(right).ok()
                }
            }
            // The canonical NumberText operation holds the ordinary text even
            // when the number is absent. Addition checks its original operand
            // contract through binary_fault_free.
            ExprKind::NumberText { value, .. } => self
                .operand(value, seen)?
                .number_operand()
                .map(|_| ValueType::plain(S::String)),
            ExprKind::Template { expressions, .. } => expressions
                .iter()
                .all(|value| self.operand(value, seen).is_some())
                .then_some(ValueType::plain(S::String)),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Number),
                receiver: None,
                arguments,
            } => {
                let [argument] = arguments.as_slice() else {
                    return None;
                };
                self.operand(argument, seen)?
                    .number_operand()
                    .map(|_| ValueType::plain(S::Number))
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.direct_return(*function, seen),
            ExprKind::Await(_)
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::PromiseThen { .. } => None,
        }?;
        Self::ordinary(ty)
    }
}
