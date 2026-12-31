//! Write a Boolean guard function, or a number helper of one expression, into the expression that
//! calls it.
//!
//! The range analyses give a parameter one range for the whole program, the join of what every
//! call site passes. `onBoard(r, c)` called with `r + 2` at one site and `r - 2` at another
//! therefore compares a parameter in `[-2, 9]` and decides nothing, although each call has an
//! argument whose range decides most of the comparisons. The same comparisons written at the call
//! are decided from that call's own ranges. A guard of a few comparisons, called with arguments
//! that are cheap and have no effect, is copied into the call with its parameters replaced by the
//! arguments.
//!
//! Why only arguments that are locals, literals and sums of them: each parameter may be read
//! several times, and an argument with an effect or a cost would then run several times. Why only
//! a body of operators that `typeudon_hir::operators` calls total: nothing in it can write, halt, throw
//! or depend on the identity of the function. The function stays for the calls that pass something else.
//!
//! A helper that turns one number into another (`toMailbox(sq)`, `fromMailbox(i)`) needs the same
//! for a different reason: its parameter is the join of every call, so a call whose argument is
//! narrow returns what the widest call would, and a value that flows back through an array
//! element into the widest call widens all of them in turn. Written at the call, each result
//! follows its own argument.
use super::specialise_calls::{drop_uncalled, pinned};
use super::split_entries::{Next, carry_facts};
use anyhow::Result;
use typeudon_hir::operators::total_value;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// The most nodes of a guard's expression.
const MAX_NODES: usize = 40;

/// A guard: its parameters, and the returned expression.
pub(super) struct Guard {
    pub(super) parameters: Vec<BindingId>,
    pub(super) body: Expr,
}

/// The cost rule of a copy: few nodes and no `?:` or `??`. Why no choice: a helper that picks
/// between two values ran more instructions written out at its calls than called.
fn copyable(expr: &Expr) -> bool {
    struct Cost(usize, bool);
    impl Visit for Cost {
        fn expr(&mut self, expr: &Expr) {
            self.0 += 1;
            self.1 |= matches!(
                expr.kind,
                ExprKind::Conditional { .. }
                    | ExprKind::Logical {
                        operator: LogicalOperator::Coalesce,
                        ..
                    }
            );
            visit::walk_expr(self, expr);
        }
    }
    let mut cost = Cost(0, false);
    cost.expr(expr);
    cost.0 <= MAX_NODES && !cost.1
}

/// Whether the expression is worth copying and is only operators of number parameters and literals
/// that `operators` says can neither halt nor throw, and rounding of them. Nothing in them can
/// write or read the heap.
fn plain(expr: &Expr, parameters: &[BindingId]) -> bool {
    copyable(expr) && total(expr, parameters).is_some()
}

fn total(expr: &Expr, parameters: &[BindingId]) -> Option<ValueType> {
    let number = ValueType::plain(ScalarKind::Number);
    total_value(expr, &|leaf| match &leaf.kind {
        ExprKind::Local(id) => parameters.contains(id).then_some(number),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::Math(MathIntrinsic::Floor | MathIntrinsic::Trunc)),
            receiver: None,
            arguments,
        } => match arguments.as_slice() {
            [argument] => (total(argument, parameters)? == number).then_some(number),
            _ => None,
        },
        _ => None,
    })
}

/// The parameters and the returned expression of a function that is one `return` of a Number or
/// Boolean over Number parameters, whose callers may then write it out.
fn single_return<'a>(
    function: &'a Function,
    id: &FunctionId,
    pinned: &HashSet<FunctionId>,
) -> Option<(Vec<BindingId>, &'a Expr)> {
    if function.is_async
        || function.object_fields.is_some()
        || pinned.contains(id)
        || function.parameters.is_empty()
        || !function.default_locals.is_empty()
        || !function.body.bindings.is_empty()
        || !(function.return_kind == ReturnKind::Value(ValueType::plain(ScalarKind::Boolean))
            || function.return_kind == ReturnKind::Value(ValueType::plain(ScalarKind::Number)))
        || function.parameters.iter().any(|parameter| {
            !matches!(parameter.initialization, ParameterInit::Required)
                || parameter.ty != ValueType::plain(ScalarKind::Number)
        })
    {
        return None;
    }
    let [statement] = function.body.statements.as_slice() else {
        return None;
    };
    let StmtKind::Return(Some(body)) = &statement.kind else {
        return None;
    };
    let parameters = function.parameters.iter().map(|p| p.binding).collect();
    Some((parameters, body))
}

fn guards(program: &Program, pinned: &HashSet<FunctionId>) -> HashMap<FunctionId, Guard> {
    let mut found = HashMap::default();
    for (id, function) in &program.functions {
        if function.kind != CallableKind::FreeFunction || function.object_shape.is_some() {
            continue;
        }
        if let Some((parameters, body)) = single_return(function, id, pinned)
            && plain(body, &parameters)
        {
            found.insert(
                *id,
                Guard {
                    parameters,
                    body: body.clone(),
                },
            );
        }
    }
    found
}

/// The methods that return `this.field[index] ?? default` of their one parameter, by function.
pub(super) fn readers(
    program: &Program,
    pinned: &HashSet<FunctionId>,
) -> HashMap<FunctionId, Guard> {
    let mut found = HashMap::default();
    for (id, function) in &program.functions {
        if !matches!(
            function.kind,
            CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) {
            continue;
        }
        if let Some((parameters, body)) = single_return(function, id, pinned)
            && let [_] = parameters.as_slice()
            && own_element(body, &parameters)
        {
            found.insert(
                *id,
                Guard {
                    parameters,
                    body: body.clone(),
                },
            );
        }
    }
    found
}

/// `this.field`, with the receiver written or left out.
fn own_field(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Get {
            target: FieldTarget::Object { .. },
            receiver,
        } if receiver.as_ref().is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
    )
}

/// `this.field[index]` or `this.field[index] ?? default`, with an index and a default that are
/// plain: the read a table wraps (`at(i)` of a board).
fn own_element(expr: &Expr, parameters: &[BindingId]) -> bool {
    let element = |expr: &Expr| match &expr.kind {
        ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
            own_field(array) && plain(index, parameters)
        }
        _ => false,
    };
    match &expr.kind {
        ExprKind::Logical {
            operator: LogicalOperator::Coalesce,
            left,
            right,
        } => element(left) && plain(right, parameters),
        _ => element(expr),
    }
}

/// An argument that is a local, a literal, or a sum or difference of two of them.
fn cheap(expr: &Expr) -> bool {
    let operand = |expr: &Expr| {
        matches!(
            expr.kind,
            ExprKind::Local(_) | ExprKind::Literal(Literal::Number(_) | Literal::Int32(_))
        )
    };
    match &expr.kind {
        ExprKind::Binary {
            operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
            left,
            right,
        } => operand(left) && operand(right),
        _ => operand(expr),
    }
}

/// Gives every expression of a copy an identity of its own, so that facts keyed by expression
/// stay distinct per site.
pub(super) struct Reid<'a> {
    pub(super) next: &'a mut Next,
    /// `(old, new)`, for the facts keyed by the old identity.
    pub(super) renamed: Vec<(ExprId, ExprId)>,
    pub(super) failed: bool,
}

impl VisitMut for Reid<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        match self.next.expression_id() {
            Ok(id) => self.renamed.push((std::mem::replace(&mut expr.id, id), id)),
            Err(_) => self.failed = true,
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// Replaces each read of a parameter by a copy of its argument.
pub(super) struct Substitute<'a> {
    pub(super) values: &'a HashMap<BindingId, &'a Expr>,
}

impl VisitMut for Substitute<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Local(id) = expr.kind
            && let Some(value) = self.values.get(&id)
        {
            let origin = expr.origin;
            *expr = (*value).clone();
            expr.origin = origin;
            return;
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// A synchronous free function whose only evaluation reads its only argument.
fn record_identity(function: &Function) -> Option<ShapeId> {
    if function.kind != CallableKind::FreeFunction
        || function.is_async
        || function.never
        || function.object_shape.is_some()
        || function.object_fields.is_some()
        || !function.default_locals.is_empty()
        || !function.body.bindings.is_empty()
    {
        return None;
    }
    let [parameter] = function.parameters.as_slice() else {
        return None;
    };
    let Some(PayloadKind::Object(shape)) = parameter.ty.payload else {
        return None;
    };
    if !matches!(parameter.initialization, ParameterInit::Required)
        || parameter.ty != ValueType::object(shape)
        || function.return_kind != ReturnKind::Value(parameter.ty)
    {
        return None;
    }
    let [statement] = function.body.statements.as_slice() else {
        return None;
    };
    match &statement.kind {
        StmtKind::Return(Some(Expr {
            kind: ExprKind::Local(binding),
            ..
        })) if *binding == parameter.binding => Some(shape),
        _ => None,
    }
}

struct Inline<'a> {
    guards: &'a HashMap<FunctionId, Guard>,
    record_identities: &'a HashMap<FunctionId, ShapeId>,
    next: &'a mut Next,
    used: HashSet<FunctionId>,
    renamed: Vec<(ExprId, ExprId)>,
}

impl VisitMut for Inline<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        let ExprKind::Call {
            target:
                CallTarget::Project {
                    function,
                    kind,
                    shape,
                },
            receiver: None,
            arguments,
        } = &mut expr.kind
        else {
            return;
        };
        // An exact, non-nullable record does not need a parameter or result
        // conversion. Unlike a general guard, moving this argument into the same
        // expression position reads it exactly once, even when its fields run code.
        if *kind == CallableKind::FreeFunction
            && shape.is_none()
            && let Some(identity_shape) = self.record_identities.get(function)
            && matches!(arguments.as_slice(), [Expr { kind: ExprKind::Record { shape, .. }, .. }] if shape == identity_shape)
        {
            self.used.insert(*function);
            *expr = arguments.pop().expect("one checked argument");
            return;
        }
        let Some(guard) = self.guards.get(function) else {
            return;
        };
        if arguments.len() != guard.parameters.len() || !arguments.iter().all(cheap) {
            return;
        }
        let values: HashMap<BindingId, &Expr> = guard
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter())
            .collect();
        let mut body = guard.body.clone();
        let mut substitute = Substitute { values: &values };
        substitute.expr(&mut body);
        let mut reid = Reid {
            next: self.next,
            renamed: Vec::new(),
            failed: false,
        };
        reid.expr(&mut body);
        if reid.failed {
            return;
        }
        self.renamed.append(&mut reid.renamed);
        body.origin = expr.origin;
        self.used.insert(*function);
        *expr = body;
    }
}

pub fn inline_guards(program: &mut Program, helpers: &HashSet<FunctionId>) -> Result<()> {
    let pinned = pinned(program, helpers);
    let guards = guards(program, &pinned);
    let record_identities: HashMap<_, _> = program
        .functions
        .iter()
        .filter(|(id, _)| !pinned.contains(id))
        .filter_map(|(id, function)| Some((*id, record_identity(function)?)))
        .collect();
    if guards.is_empty() && record_identities.is_empty() {
        return Ok(());
    }
    let mut next = Next::after(program);
    let mut inline = Inline {
        guards: &guards,
        record_identities: &record_identities,
        next: &mut next,
        used: HashSet::default(),
        renamed: Vec::new(),
    };
    visit_mut::program(&mut inline, program);
    let Inline {
        used: mut made,
        renamed,
        ..
    } = inline;
    for (old, new) in renamed {
        carry_facts(program, old, new);
    }
    drop_uncalled(program, &mut made);
    Ok(())
}
