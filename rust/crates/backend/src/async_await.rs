use super::*;
use hir::flow::{Index, Kind};
use hir::visit::{self, Visit};

pub(super) use hir::{may_be_adopted, may_be_thenable};

/// Type of a fulfilled project's async completion. Like an ordinary call, a
/// void body has no value of its own; the completion delivers undefined instead.
pub(super) fn completion_type(kind: ReturnKind) -> ValueType {
    match kind {
        ReturnKind::Void => ValueType::UNDEFINED,
        ReturnKind::Value(ty) => ty,
    }
}

/// Requires that a value of this type settles the Promise it is awaited from or fulfills: one that
/// may have a `then` would be adopted instead.
pub(super) fn require_settled(ty: ValueType) -> Result<()> {
    if may_be_thenable(ty) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::AwaitingAnUnknownOrInterfaceTypedValue,
            format_args!(
                "awaiting an unknown or interface-typed value that may be a thenable is not supported yet"
            ),
        ));
    }
    Ok(())
}

pub(super) use hir::flow::{AsyncProjectCall, direct_async_project_call};

/// Representation used to collect completed values in an array.
fn combinator_array_element(ty: ValueType) -> Option<ArrayElementKind> {
    match ty.payload {
        Some(PayloadKind::Scalar(kind)) if ty == ValueType::plain(kind) => {
            Some(ArrayElementKind::Scalar(kind))
        }
        Some(PayloadKind::Object(shape)) if ty == ValueType::object(shape) => {
            Some(ArrayElementKind::Object(shape))
        }
        // A result that is an array is a reference element of a nested array, as a record is.
        Some(PayloadKind::Array(element)) if ty == ValueType::array(element) => element.nested(1),
        _ => None,
    }
}

pub(super) fn combinator_element_kind(ty: ValueType) -> Result<ArrayElementKind> {
    if let Some(kind) = combinator_array_element(ty) {
        Ok(kind)
    } else {
        Err(crate::refusals::reject(
            crate::refusals::RuleId::PromiseAllResultsAreSupportedOverPlain,
            format_args!(
                "Promise.all results are supported over plain number, boolean, string, record and array values only"
            ),
        ))
    }
}

/// The results of a combinator's elements. What a call of a project function answers has the type its
/// declaration returns, so the elements need not be started to judge them.
///
/// `carried` is whether a result of an element is read as the result of the combinator, and `stored`
/// whether the combinator is a Promise that is kept, whose cell takes only a plain element.
pub(super) fn combinator_results(
    program: &Program,
    name: &str,
    calls: &[AsyncProjectCall<'_>],
    carried: bool,
    stored: bool,
) -> Result<Vec<ValueType>> {
    let types: Vec<_> = calls
        .iter()
        .map(|(_, function, _, _)| completion_type(program.functions[function].return_kind))
        .collect();
    for ty in &types {
        require_settled(*ty)?;
    }
    if carried && types.iter().any(|ty| *ty != types[0]) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::PromiseNameIsNotSupportedOverElements,
            format_args!("Promise.{name} is not supported over elements of different result types"),
        ));
    }
    if carried && stored && types[0] != ValueType::UNDEFINED {
        combinator_element_kind(types[0])?;
    }
    Ok(types)
}

/// The callable return slots fix the result of a directly awaited, homogeneous
/// combinator. A used `all` shares the emitter's scalar or record element contract;
/// a used `race` remains limited here to scalar or void results.
pub(super) fn direct_combinator_completion(
    program: &Program,
    race: bool,
    elements: &[Expr],
) -> Option<ValueType> {
    let completion = |expression| {
        let (_, function, _, _) = direct_async_project_call(program, expression)?;
        Some(completion_type(
            program.functions.get(&function)?.return_kind,
        ))
    };
    let (head, tail) = elements.split_first()?;
    let ty = completion(head)?;
    if !tail.iter().all(|element| completion(element) == Some(ty)) {
        return None;
    }
    if race && ty == ValueType::UNDEFINED {
        return Some(ty);
    }
    let kind = combinator_array_element(ty)?;
    if race && !matches!(kind, ArrayElementKind::Scalar(_)) {
        return None;
    }
    Some(if race { ty } else { ValueType::array(kind) })
}

/// Whether lowering requested a result from an awaited combinator. When the
/// result was discarded, the transport delivers only an undefined placeholder,
/// not the JavaScript fulfillment value.
pub(super) fn discarded_combinator_type(results: bool) -> Option<ValueType> {
    (!results).then_some(ValueType::UNDEFINED)
}

/// What keeps a body from being a direct tail call of its awaited callee.
const SUSPENDS_OR_LEAVES: [Kind; 4] = [Kind::Await, Kind::Return, Kind::Try, Kind::Throw];

pub(super) struct AwaitFacts {
    pub tail: HashSet<FunctionId>,
    pub suspend: HashSet<FunctionId>,
    pub child_calls: bool,
    pub pending_cells: bool,
    /// The functions whose call is started as a cell, which rejects if the function throws.
    pub started: HashSet<FunctionId>,
    /// The elements of awaited combinators, whose rejection goes unread when a later operand
    /// throws.
    pub combined: HashSet<FunctionId>,
    /// The program makes or receives a cell without one of its own functions failing.
    pub rejected_cells: bool,
}

/// Identify terminal await shortcuts and bodies requiring independent frames.
pub(super) fn analyze(program: &Program, index: &Index) -> Result<AwaitFacts> {
    // A Promise started where it is stored may be awaited long after, so its callee needs a job
    // frame of its own whoever starts it, and a cell may then still be pending where it is read.
    let mut started = HashSet::default();
    for call in index.promise_starts() {
        let ExprKind::Call {
            receiver: Some(call),
            ..
        } = &call.kind
        else {
            continue;
        };
        // A stored combinator starts each of its elements, which are direct calls.
        let elements = match &call.kind {
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCombinator { .. }),
                arguments,
                ..
            } => arguments.iter().collect(),
            _ => vec![&**call],
        };
        for element in elements {
            if let ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } = &element.kind
            {
                started.insert(*function);
            }
        }
    }
    let peer_cells = program
        .fields
        .iter()
        .any(|field| field.identity == hir::ASYNC_PEER_CONTEXT);
    // An executor that may not settle leaves a cell a reader has to wait for, as a started one does.
    // A combinator over an array value is a cell that a later job settles.
    let pending_cells =
        !started.is_empty() || peer_cells || index.pending_executor() || index.held_combinator();
    let mut functions = HashSet::default();
    let mut suspend = HashSet::default();
    for function in program.functions.values() {
        let body = index.stmts_span(&function.body.statements);
        if !index.contains(Kind::Await, body) {
            continue;
        }
        if function.is_async {
            suspend.insert(function.id);
        }
        let Some(Stmt {
            kind: StmtKind::Return(Some(tail)),
            ..
        }) = function.body.statements.last()
        else {
            continue;
        };
        let ExprKind::Await(argument) = &tail.kind else {
            continue;
        };
        // A combinator is a join the awaiting function waits on, which the tail shortcut (a direct
        // call of its callee's body) has no way to emit.
        // A cell that may be pending cannot be read by a function that has no job frame to wait in.
        if !function.is_async
            || !matches!(function.return_kind, ReturnKind::Value(_))
            || matches!(
                &argument.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseCombinator { .. }),
                    ..
                }
            )
            || (pending_cells
                && matches!(
                    &argument.kind,
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseCellValue(..)),
                        ..
                    }
                ))
        {
            continue;
        }
        let before = &function.body.statements[..function.body.statements.len() - 1];
        let suspends_or_leaves = |span| {
            SUSPENDS_OR_LEAVES
                .iter()
                .any(|kind| index.contains(*kind, span))
        };
        if suspends_or_leaves(index.stmts_span(before))
            || suspends_or_leaves(index.expr_span(argument.id))
        {
            continue;
        }
        functions.insert(function.id);
        suspend.remove(&function.id);
    }
    struct AwaitedCalls {
        targets: Vec<FunctionId>,
        combined: HashSet<FunctionId>,
    }
    impl Visit for AwaitedCalls {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Await(argument) = &expr.kind {
                match &argument.kind {
                    ExprKind::Call {
                        target: CallTarget::Project { function, .. },
                        ..
                    } => self.targets.push(*function),
                    // The elements are started and awaited by the combinator.
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseCombinator { .. }),
                        arguments,
                        ..
                    } => {
                        for element in arguments {
                            if let ExprKind::Call {
                                target: CallTarget::Project { function, .. },
                                ..
                            } = &element.kind
                            {
                                self.targets.push(*function);
                                self.combined.insert(*function);
                            }
                        }
                    }
                    _ => {}
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut edges = Vec::new();
    let mut combined = HashSet::default();
    for function in program
        .functions
        .values()
        .filter(|function| function.is_async)
    {
        let mut calls = AwaitedCalls {
            targets: Vec::new(),
            combined: HashSet::default(),
        };
        for statement in &function.body.statements {
            calls.stmt(statement);
        }
        combined.extend(calls.combined);
        edges.extend(
            calls
                .targets
                .into_iter()
                .filter(|target| program.functions[target].is_async)
                .map(|target| (function.id, target)),
        );
    }
    let mut callers: HashMap<FunctionId, Vec<FunctionId>> = HashMap::default();
    for &(caller, callee) in &edges {
        callers.entry(callee).or_default().push(caller);
    }
    let mut pending: Vec<_> = callers
        .keys()
        .chain(started.iter())
        .copied()
        .filter(|callee| suspend.contains(callee) || functions.contains(callee))
        .collect();
    let mut visited = HashSet::default();
    while let Some(callee) = pending.pop() {
        if !visited.insert(callee) {
            continue;
        }
        suspend.insert(callee);
        functions.remove(&callee);
        for &caller in callers.get(&callee).into_iter().flatten() {
            suspend.insert(caller);
            functions.remove(&caller);
            pending.push(caller);
        }
    }
    Ok(AwaitFacts {
        tail: functions,
        suspend,
        child_calls: !edges.is_empty() || pending_cells,
        pending_cells,
        rejected_cells: index.rejected_cells() || peer_cells,
        started,
        combined,
    })
}

impl Emitter<'_> {
    pub(super) fn tail_await_value(&mut self, argument: &Expr) -> Result<Value> {
        let value = if let ExprKind::Call {
            target:
                CallTarget::Project {
                    function,
                    kind,
                    shape,
                },
            receiver,
            arguments,
        } = &argument.kind
            && self.methods[function].is_async
        {
            let target = CallTarget::Project {
                function: *function,
                kind: *kind,
                shape: *shape,
            };
            let throwing = receiver
                .iter()
                .any(|value| self.facts.exceptions.expression(value))
                || arguments
                    .iter()
                    .any(|value| self.facts.exceptions.expression(value));
            // The operands run before there is a Promise to wait for, so a call whose operands
            // may fail evaluates them before the flag is raised.
            let operands = if throwing && self.mode.outlined {
                Some((
                    self.call_receiver(target, receiver.as_deref(), arguments)?,
                    self.arguments(arguments)?,
                ))
            } else {
                None
            };
            let saved = self.mode.outlined.then(|| self.begin_awaited_settlement());
            self.mode.allowed_async_call = Some(*function);
            let result = match operands {
                Some((receiver_value, argument_values)) => {
                    self.invoke_project(target, receiver_value, argument_values)
                }
                None => self.call(target, receiver.as_deref(), arguments),
            };
            self.mode.allowed_async_call = None;
            if let Some(saved) = saved {
                self.restore_awaited_rejection(saved);
            }
            result?.unwrap_or_else(|| Value::absent(completion_type(ReturnKind::Void)))
        } else if let ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellValue(ty, read)),
            receiver: Some(cell),
            ..
        } = &argument.kind
        {
            self.tail_cell(cell, *ty, *read)?
        } else if matches!(
            argument.kind,
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseReject),
                ..
            }
        ) && self.mode.outlined
        {
            let saved = self.begin_awaited_settlement();
            let value = self.expression(argument);
            self.restore_awaited_rejection(saved);
            value?
        } else {
            self.expression(argument)?
        };
        require_settled(value.ty)?;
        Ok(value)
    }
}
