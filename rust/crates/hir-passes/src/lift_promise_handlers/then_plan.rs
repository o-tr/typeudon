//! How a `then` chain left as a statement decomposes. The lifting reads it to decide what the
//! dispatch routine can run, and the backend emits from it, so both see the same chain.
use typeudon_hir::*;

/// What a handler that feeds the next one gives it.
pub enum Feed {
    Value(ValueType),
    /// A block body: the dispatch routine takes a value from an expression only.
    NotExpression,
    NotPrimitive,
}

fn return_payload(handler: &PromiseHandler) -> Option<PayloadKind> {
    super::awaited(handler.return_kind).payload
}

/// Whether what `handler` returns may be a Promise, whose state the derived Promise adopts: its
/// type says so, or does not say what the value is. Whether the program calls anything else that
/// has a `then` is settled when the handler is registered.
pub fn may_return_promise(handler: &PromiseHandler) -> bool {
    matches!(
        return_payload(handler),
        Some(PayloadKind::Builtin(BuiltinKind::Promise) | PayloadKind::Unknown)
    )
}

pub(super) fn returns_promise(handler: &PromiseHandler) -> bool {
    return_payload(handler) == Some(PayloadKind::Builtin(BuiltinKind::Promise))
}

/// A handler result cell holds a primitive scalar set, absence, or an opaque unknown value.
/// This is a representation check, not proof of a primitive result or promise adoption;
/// registration and chain compatibility still establish the actual handler contract.
pub fn handler_result_fits(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        None | Some(PayloadKind::Scalar(_) | PayloadKind::Unknown | PayloadKind::OpaqueNonThenable)
    ) || typeudon_hir::flow::ordinary_entry_carrier(ty)
}

/// Actual own returns of a reaction. Expressions may register other reactions, whose
/// returns belong to a different execution; only statement children belong here.
pub(super) struct HandlerReturns<'a> {
    pub values: Vec<Option<&'a Expr>>,
    pub falls_through: bool,
    pub has_try: bool,
}

impl<'a> HandlerReturns<'a> {
    pub(super) fn of(handler: &'a PromiseHandler) -> Self {
        let mut returns = Self {
            values: Vec::new(),
            falls_through: false,
            has_try: false,
        };
        match &handler.body {
            PromiseHandlerBody::Expression(value) => returns.values.push(Some(value)),
            PromiseHandlerBody::Block(block) => {
                for statement in &block.statements {
                    returns.statement(statement);
                }
                returns.falls_through =
                    typeudon_hir::completion_flow::falls_through(&block.statements);
            }
        }
        returns
    }
    fn statement(&mut self, statement: &'a Stmt) {
        match &statement.kind {
            StmtKind::Return(value) => {
                self.values.push(value.as_ref());
                return;
            }
            StmtKind::Try { .. } => self.has_try = true,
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
            | StmtKind::Throw(_) => {}
        }
        typeudon_hir::visit::for_each_stmt_child(statement, |child| {
            if let typeudon_hir::visit::Child::Stmt(statement) = child {
                self.statement(statement);
            }
        });
    }
}

pub(super) fn returns_binding(value: &Expr, binding: BindingId) -> bool {
    value.direct_local() == Some(binding)
        || typeudon_hir::actions::plain_local_replacement(value, binding).is_some()
}

fn proved_return_carrier(
    value: &Expr,
    binding: BindingId,
    storage: ValueType,
    declared: ValueType,
    checked: &HashMap<ExprId, ValueType>,
) -> Option<ValueType> {
    use typeudon_hir::flow::{checked_expression_carrier, ordinary_entry_carrier};
    if returns_binding(value, binding) {
        return Some(storage);
    }
    if let Some((yes, no)) = value.conditional_arms() {
        let yes = proved_return_carrier(yes, binding, storage, declared, checked)?;
        let no = proved_return_carrier(no, binding, storage, declared, checked)?;
        yes.join(no).ok()
    } else {
        checked_expression_carrier(value, checked)
            .or_else(|| {
                (declared != ValueType::UNDEFINED && ordinary_entry_carrier(declared))
                    .then_some(declared)
            })
            .filter(|ty| ordinary_entry_carrier(*ty))
    }
}

/// Selected normal completions that return the retained Promise cell for adoption.
pub(super) struct AdoptionProof {
    pub defer_try: bool,
    pub mixed_bare: bool,
}

/// Result of a handler whose original entry is either unobserved or retained in its proved
/// actual ordinary carrier, with every replacement in that same storage. This is distinct from the opaque checked result cell:
/// a returned local now has a proved value, but a different returned Promise or unknown
/// value could still require adoption. Include every bare return and normal fallthrough.
pub(super) fn retained_result(
    handler: &PromiseHandler,
    binding: BindingId,
    storage: ValueType,
    checked: &HashMap<ExprId, ValueType>,
) -> Option<ReturnKind> {
    use typeudon_hir::flow::ordinary_entry_carrier;
    let returns = HandlerReturns::of(handler);
    let declared = super::awaited(handler.return_kind);
    let carrier = |value: Option<&Expr>| match value {
        None => Some(ValueType::UNDEFINED),
        Some(value) => proved_return_carrier(value, binding, storage, declared, checked),
    };
    let mut result = returns.falls_through.then_some(ValueType::UNDEFINED);
    for value in returns.values {
        let value = carrier(value)?;
        result = Some(match result {
            Some(previous) => previous.join(value).ok()?,
            None => value,
        });
        if !result.is_some_and(|ty| {
            ordinary_entry_carrier(ty)
                || (storage == ValueType::OPAQUE_NON_THENABLE && ty == storage)
        }) {
            return None;
        }
    }
    Some(super::returning(result.unwrap_or(ValueType::UNDEFINED)))
}

/// Normal completions that return only the retained Promise cell and optional bare returns.
pub(super) fn retained_adoption_proof(
    handler: &PromiseHandler,
    binding: BindingId,
) -> Option<AdoptionProof> {
    HandlerReturns::of(handler).adoption(binding)
}

impl HandlerReturns<'_> {
    pub(super) fn adoption(&self, binding: BindingId) -> Option<AdoptionProof> {
        if self.falls_through || self.values.is_empty() {
            return None;
        }
        let mut has_adopt = false;
        let mut has_bare = false;
        for value in &self.values {
            match value {
                None => has_bare = true,
                Some(expr) if returns_binding(expr, binding) => has_adopt = true,
                Some(_) => return None,
            }
        }
        has_adopt.then_some(AdoptionProof {
            defer_try: self.has_try,
            mixed_bare: has_bare,
        })
    }
}

/// The ordinary read-only rejection identity completion. The same selected
/// return proof is consumed by the reason producer query and the lifting.
pub(super) fn read_only_adoption(handler: &PromiseHandler) -> Option<(BindingId, AdoptionProof)> {
    let [parameter] = handler.parameters.as_slice() else {
        return None;
    };
    if parameter.declared != ValueType::UNKNOWN
        || handler.asynchronous.is_some()
        || typeudon_hir::catch_mutations::rejection_parameter_requires_storage(handler)
    {
        return None;
    }
    let binding = parameter.id;
    Some((binding, retained_adoption_proof(handler, binding)?))
}

pub fn feed(handler: &PromiseHandler) -> Feed {
    if !matches!(handler.body, PromiseHandlerBody::Expression(_)) {
        return Feed::NotExpression;
    }
    let result = super::awaited(handler.return_kind);
    if !handler_result_fits(result) {
        return Feed::NotPrimitive;
    }
    Feed::Value(result)
}

/// Whether the dispatch routine can run the chain that `promise.then(fulfilled, rejected)` ends:
/// the plan reaches a Promise that is not a `then`, and each handler that feeds another has a
/// value to give it.
pub(super) fn dispatchable(
    promise: &Expr,
    fulfilled: &Option<Box<PromiseHandler>>,
    rejected: &Option<Box<PromiseHandler>>,
) -> bool {
    let plan = then_plan(promise, fulfilled, rejected);
    !matches!(plan.inner.kind, ExprKind::PromiseThen { .. })
        && plan.steps.iter().all(|step| match step {
            ThenStep::Result(handler) => matches!(feed(handler), Feed::Value(_)),
            ThenStep::Prepare(..) => true,
        })
}

/// One check of the handlers of a dropped `then` chain, in the order the emitter makes them.
pub enum ThenStep<'e> {
    /// `chain_result`: the handler feeds the next one.
    Result(&'e PromiseHandler),
    /// A member of the flattened chain, with whether it handles a rejection only.
    Prepare(&'e PromiseHandler, bool),
}

/// How a dropped `then` expression decomposes: the Promise it observes, the handlers of its
/// first stage, and the flattened chain behind it. Why a plan rather than control flow: the
/// emitter and the admission walk must decompose a chain identically.
pub struct ThenPlan<'e> {
    pub steps: Vec<ThenStep<'e>>,
    pub inner: &'e Expr,
    pub fulfilled: Option<&'e PromiseHandler>,
    pub rejected: Option<&'e PromiseHandler>,
    pub delayed: bool,
    pub following: Option<&'e PromiseHandler>,
}

pub fn then_plan<'e>(
    promise: &'e Expr,
    fulfilled: &'e Option<Box<PromiseHandler>>,
    rejected: &'e Option<Box<PromiseHandler>>,
) -> ThenPlan<'e> {
    if let Some(plan) = catch_then_plan(promise, fulfilled, rejected) {
        return plan;
    }
    let plain = |inner, fulfilled, rejected, delayed, following| ThenPlan {
        steps: Vec::new(),
        inner,
        fulfilled,
        rejected,
        delayed,
        following,
    };
    if fulfilled.is_none()
        && let Some(catch) = rejected.as_deref()
    {
        let mut handlers = Vec::new();
        let mut inner = promise;
        while let ExprKind::PromiseThen {
            promise,
            fulfilled: Some(handler),
            rejected: None,
        } = &inner.kind
        {
            handlers.push(handler.as_ref());
            inner = promise;
        }
        if handlers.len() > 1 && !matches!(inner.kind, ExprKind::PromiseThen { .. }) {
            handlers.reverse();
            let mut steps: Vec<_> = handlers.iter().map(|h| ThenStep::Result(h)).collect();
            steps.extend(handlers[1..].iter().map(|h| ThenStep::Prepare(h, false)));
            steps.push(ThenStep::Prepare(catch, true));
            return ThenPlan {
                steps,
                ..plain(inner, Some(handlers[0]), None, false, None)
            };
        }
    }
    if rejected.is_none()
        && let Some(last) = fulfilled.as_deref()
    {
        let mut handlers = vec![last];
        let mut inner = promise;
        while let ExprKind::PromiseThen {
            promise,
            fulfilled: Some(handler),
            rejected: None,
        } = &inner.kind
        {
            handlers.push(handler);
            inner = promise;
        }
        if handlers.len() > 1 && !matches!(inner.kind, ExprKind::PromiseThen { .. }) {
            handlers.reverse();
            let mut steps: Vec<_> = handlers[..handlers.len() - 1]
                .iter()
                .map(|h| ThenStep::Result(h))
                .collect();
            steps.extend(handlers[1..].iter().map(|h| ThenStep::Prepare(h, false)));
            return ThenPlan {
                steps,
                ..plain(inner, Some(handlers[0]), None, false, None)
            };
        }
    }
    if fulfilled.is_none()
        && rejected.is_some()
        && let ExprKind::PromiseThen {
            promise: inner,
            fulfilled: Some(first),
            rejected: None,
        } = &promise.kind
    {
        return plain(inner, Some(first), rejected.as_deref(), true, None);
    }
    if fulfilled.is_none()
        && rejected.is_some()
        && let ExprKind::PromiseThen {
            promise: inner,
            fulfilled: None,
            rejected: Some(first),
        } = &promise.kind
    {
        return plain(inner, None, Some(first), true, rejected.as_deref());
    }
    plain(
        promise,
        fulfilled.as_deref(),
        rejected.as_deref(),
        false,
        None,
    )
}

// The fulfillment-chain flattening of `then_plan` cannot take this shape: it skips a rejection
// handler only at the tail of a chain.
fn catch_then_plan<'e>(
    promise: &'e Expr,
    fulfilled: &'e Option<Box<PromiseHandler>>,
    rejected: &'e Option<Box<PromiseHandler>>,
) -> Option<ThenPlan<'e>> {
    let mut links = vec![(fulfilled.as_deref(), rejected.as_deref())];
    let mut inner = promise;
    while let ExprKind::PromiseThen {
        promise,
        fulfilled,
        rejected,
    } = &inner.kind
    {
        links.push((fulfilled.as_deref(), rejected.as_deref()));
        inner = promise;
    }
    links.reverse();
    let (&(head, Some(catch)), rest) = links.split_first()? else {
        return None;
    };
    let (stages, tail) = match rest.split_last() {
        Some((&(None, Some(tail)), stages)) => (stages, Some(tail)),
        _ => (rest, None),
    };
    let mut handlers = Vec::with_capacity(stages.len());
    for &link in stages {
        let (Some(handler), None) = link else {
            return None;
        };
        handlers.push(handler);
    }
    if handlers.is_empty() {
        return None;
    }
    let mut steps = vec![ThenStep::Result(catch)];
    steps.extend(head.map(ThenStep::Result));
    for (index, handler) in handlers.iter().enumerate() {
        if tail.is_some() || index + 1 < handlers.len() {
            steps.push(ThenStep::Result(handler));
        }
        steps.push(ThenStep::Prepare(handler, false));
    }
    steps.extend(tail.map(|tail| ThenStep::Prepare(tail, true)));
    Some(ThenPlan {
        steps,
        inner,
        fulfilled: head,
        rejected: Some(catch),
        delayed: false,
        following: None,
    })
}
