//! Gives each call a callee of its own, so that an analysis names every invocation's allocations,
//! and writes the literals the call passes into that copy, folding the branches they decide.
//! The copies are for analysis only: nothing is emitted from them.
use super::split_entries::{Next, copy_sliced_function};
use typeudon_hir::actions::AssignedLocals;
use typeudon_hir::actions::same_storage;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit,
    visit_mut::{self, VisitMut},
    *,
};

const BUDGET: usize = 2048;

struct Retarget<'a> {
    chain: &'a [FunctionId],
    wanted: Vec<(ExprId, FunctionId, Vec<Option<Literal>>)>,
    made: HashMap<ExprId, FunctionId>,
}

impl VisitMut for Retarget<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &mut expr.kind
        {
            if let Some(copy) = self.made.get(&expr.id) {
                *function = *copy;
            } else if !self.chain.contains(function) {
                let literals = arguments
                    .iter()
                    .map(|argument| match &argument.kind {
                        ExprKind::Literal(literal) => Some(literal.clone()),
                        _ => None,
                    })
                    .collect();
                self.wanted.push((expr.id, *function, literals));
            }
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// The one way into a copy: the function and call that alone reach it, and its parameters.
pub struct Site {
    pub caller: FunctionId,
    pub call: ExprId,
    pub parameters: Vec<BindingId>,
}

/// The copies made under `roots`.
pub fn per_call_site(
    program: &mut Program,
    roots: &HashSet<FunctionId>,
) -> HashMap<FunctionId, Site> {
    per_call_site_where(program, roots, |_, _| true, true)
}

/// Copy only the selected producer bodies under the selected caller roots.
/// The caller supplies the complete checked invocation census. This lane
/// shares the same analysis-only identities, context chain and global budget.
pub fn per_selected_call_site(
    program: &mut Program,
    producers: &HashMap<FunctionId, HashSet<FunctionId>>,
) -> HashMap<FunctionId, Site> {
    let roots = producers.keys().copied().collect();
    per_call_site_where(
        program,
        &roots,
        |root, callee| {
            producers
                .get(&root)
                .is_some_and(|selected| selected.contains(&callee))
        },
        false,
    )
}

fn per_call_site_where(
    program: &mut Program,
    roots: &HashSet<FunctionId>,
    selected: impl Fn(FunctionId, FunctionId) -> bool,
    specialize_literals: bool,
) -> HashMap<FunctionId, Site> {
    let mut next = Next::after(program);
    let mut sites = HashMap::default();
    let mut written = AssignedLocals::default();
    if specialize_literals {
        for function in program.functions.values() {
            visit::function(&mut written, function);
        }
    }
    let written = written.0;
    let mut roots: Vec<_> = roots.iter().copied().collect();
    roots.sort_unstable();
    let mut pending: Vec<(FunctionId, Vec<FunctionId>)> =
        roots.into_iter().map(|root| (root, vec![root])).collect();
    while let Some((id, chain)) = pending.pop() {
        let Some(mut function) = program.functions.remove(&id) else {
            continue;
        };
        let mut retarget = Retarget {
            chain: &chain,
            wanted: Vec::new(),
            made: HashMap::default(),
        };
        for statement in &mut function.body.statements {
            retarget.stmt(statement);
        }
        let wanted = std::mem::take(&mut retarget.wanted);
        for (call, callee, literals) in wanted {
            let constructor = program.objects.constructor_methods.contains(&callee)
                || program.functions.get(&callee).is_none_or(|callee| {
                    callee.kind == CallableKind::Constructor || callee.object_fields.is_some()
                });
            if !selected(chain[0], callee) || constructor || sites.len() >= BUDGET {
                continue;
            }
            let Ok(mut copy) = copy_sliced_function(program, &mut next, callee) else {
                continue;
            };
            if specialize_literals {
                fold_literals(&mut copy, &program.functions[&callee], &literals, &written);
            }
            let copy_id = copy.id;
            let parameters = copy.parameters.iter().map(|p| p.binding).collect();
            program.functions.insert(copy_id, copy);
            retarget.made.insert(call, copy_id);
            sites.insert(
                copy_id,
                Site {
                    caller: id,
                    call,
                    parameters,
                },
            );
            let mut chain = chain.clone();
            chain.push(callee);
            pending.push((copy_id, chain));
        }
        for statement in &mut function.body.statements {
            retarget.stmt(statement);
        }
        program.functions.insert(id, function);
    }
    sites
}

/// Write the literal arguments of one call into its copy. A parameter that any store writes, or
/// that has a default, keeps its binding: the literal would not be what a read sees.
fn fold_literals(
    copy: &mut Function,
    original: &Function,
    literals: &[Option<Literal>],
    written: &HashSet<BindingId>,
) {
    let values: HashMap<_, _> = literals
        .iter()
        .zip(&copy.parameters)
        .zip(&original.parameters)
        .filter(|(_, source)| {
            matches!(source.initialization, ParameterInit::Required)
                && !written.contains(&source.binding)
        })
        .filter_map(|((literal, parameter), _)| Some((parameter.binding, literal.clone()?)))
        .collect();
    if values.is_empty() {
        return;
    }
    let mut simplifier = Simplifier { values };
    for statement in &mut copy.body.statements {
        simplifier.stmt(statement);
    }
}

fn absence_literal(literal: &Literal) -> Option<Literal> {
    match literal {
        Literal::Null => Some(Literal::Null),
        Literal::Undefined => Some(Literal::Undefined),
        _ => None,
    }
}

fn boolean_valued(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Literal(Literal::Boolean(_))
            | ExprKind::Binary {
                operator: BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan
                    | BinaryOperator::Equality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::StrictInequality,
                ..
            }
            | ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                ..
            }
            | ExprKind::ViewIs { .. }
    )
}

struct Simplifier {
    values: HashMap<BindingId, Literal>,
}

impl Simplifier {
    fn literal_of(&self, expr: &Expr) -> Option<Literal> {
        match &expr.kind {
            ExprKind::Literal(literal) => Some(literal.clone()),
            ExprKind::Local(id) => self.values.get(id).cloned(),
            _ => None,
        }
    }

    fn simplify_expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Local(id) = &expr.kind
            && let Some(value) = self.values.get(id)
        {
            expr.kind = ExprKind::Literal(value.clone());
            return;
        }
        visit_mut::walk_expr(self, expr);
        let mut kind = std::mem::replace(&mut expr.kind, ExprKind::Literal(Literal::Undefined));
        match &mut kind {
            ExprKind::Unary { operator, argument } => {
                if let Some(literal) = self.literal_of(argument) {
                    match operator {
                        UnaryOperator::LogicalNot => {
                            if let Some(truthy) = typeudon_hir::constant::literal_truthy(&literal) {
                                expr.kind = ExprKind::Literal(Literal::Boolean(!truthy));
                                return;
                            }
                        }
                        UnaryOperator::Void => {
                            expr.kind = ExprKind::Literal(Literal::Undefined);
                            return;
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                if let (Some(a), Some(b)) = (self.literal_of(left), self.literal_of(right)) {
                    // Why not `==`: it converts between types and equates the absent values.
                    let folded = match operator {
                        BinaryOperator::StrictEquality => {
                            typeudon_hir::constant::literal_strict_equality(&a, &b)
                        }
                        BinaryOperator::StrictInequality => {
                            typeudon_hir::constant::literal_strict_equality(&a, &b)
                                .map(|equal| !equal)
                        }
                        _ => None,
                    }
                    .map(Literal::Boolean);
                    if let Some(literal) = folded {
                        expr.kind = ExprKind::Literal(literal);
                        return;
                    }
                }
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                if let Some(literal) = self.literal_of(left) {
                    match operator {
                        LogicalOperator::And => {
                            if let Some(truthy) = typeudon_hir::constant::literal_truthy(&literal) {
                                if truthy {
                                    *expr = (**right).clone();
                                    return;
                                }
                                expr.kind = ExprKind::Literal(literal);
                                return;
                            }
                        }
                        LogicalOperator::Or => {
                            if let Some(truthy) = typeudon_hir::constant::literal_truthy(&literal) {
                                if truthy {
                                    expr.kind = ExprKind::Literal(literal);
                                    return;
                                }
                                *expr = (**right).clone();
                                return;
                            }
                        }
                        LogicalOperator::Coalesce => {
                            if matches!(literal, Literal::Null | Literal::Undefined) {
                                *expr = (**right).clone();
                                return;
                            }
                            expr.kind = ExprKind::Literal(literal);
                            return;
                        }
                    }
                } else if boolean_valued(left)
                    && let ExprKind::Literal(Literal::Boolean(value)) = &right.kind
                    && ((*operator == LogicalOperator::And && *value)
                        || (*operator == LogicalOperator::Or && !*value))
                {
                    // Why only the neutral operand: `x && false` would drop `x` and its effects.
                    *expr = (**left).clone();
                    return;
                }
            }
            ExprKind::Conditional { test, yes, no } => {
                if let Some(literal) = self.literal_of(test)
                    && let Some(truthy) = typeudon_hir::constant::literal_truthy(&literal)
                {
                    if truthy {
                        *expr = (**yes).clone();
                    } else {
                        *expr = (**no).clone();
                    }
                    return;
                }
                if let ExprKind::Binary {
                    operator:
                        operator @ (BinaryOperator::StrictEquality | BinaryOperator::StrictInequality),
                    left,
                    right,
                } = &test.kind
                {
                    let equal = *operator == BinaryOperator::StrictEquality;
                    let absent = self
                        .literal_of(right)
                        .and_then(|literal| absence_literal(&literal))
                        .map(|absent| (left.as_ref(), absent))
                        .or_else(|| {
                            self.literal_of(left)
                                .and_then(|literal| absence_literal(&literal))
                                .map(|absent| (right.as_ref(), absent))
                        });
                    if let Some((reference, absent)) = absent {
                        if equal && same_storage(yes, reference) {
                            yes.kind = ExprKind::Literal(absent);
                        } else if !equal && same_storage(no, reference) {
                            no.kind = ExprKind::Literal(absent);
                        }
                    }
                }
            }
            _ => {}
        }
        expr.kind = kind;
    }
}

impl VisitMut for Simplifier {
    fn expr(&mut self, expr: &mut Expr) {
        self.simplify_expr(expr);
    }
}
