//! What the arguments of a call and the arrays a function declares say about array lengths
//! without any range: the size a freshly made array has, and the parameters that only read their
//! array.
//!
//! ```ts
//! function build(lengths: number[]): void { for (const length of lengths) { /* ... */ } }
//! build(new Array<number>(30).fill(5));      // the argument holds 30 elements
//! ```
//!
//! Why a parameter must leave its array unchanged for a call to bound it: a push, a store or a
//! hand-over to code the escape analysis does not follow could lengthen the array under the
//! callee. The contract itself, the most elements the callers pass, is part of the call summaries
//! (`integer_ranges::calls`).
use crate::escape::{self, Escape};
use crate::hir::*;
use typeudon_hir::HashSet;

/// The element count of an expression that makes a new array of a size the source states.
pub(crate) fn fresh_length(expr: &Expr) -> Option<u32> {
    fresh_length_by(expr, &literal_count)
}

fn literal_count(value: &Expr) -> Option<u32> {
    let count = u32::try_from(typeudon_hir::literals::integer_literal(value)?).ok()?;
    // Why bounded: an `Int32` literal is a count whatever it says.
    (matches!(value.kind, ExprKind::Literal(Literal::Int32(_))) || count <= 1_000_000_000)
        .then_some(count)
}

/// `fresh_length` where `count` reads the length given to `new Array(length)`.
pub(crate) fn fresh_length_by(expr: &Expr, count: &dyn Fn(&Expr) -> Option<u32>) -> Option<u32> {
    if let Some((_, items)) = expr.direct_array_literal() {
        if items.iter().all(|item| match item {
            ArrayItem::Element(_) => true,
            ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => false,
        }) {
            return u32::try_from(items.len()).ok();
        }
        return None;
    }
    match &expr.kind {
        ExprKind::New {
            target: NewTarget::Array(_) | NewTarget::TypedArray(_),
            arguments,
            ..
        } => match arguments.as_slice() {
            [length] => count(length),
            _ => None,
        },
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            ..
        } => fresh_length_by(receiver, count).filter(|_| {
            matches!(
                receiver.kind,
                ExprKind::New {
                    target: NewTarget::Array(_) | NewTarget::TypedArray(_),
                    ..
                }
            )
        }),
        _ => None,
    }
}

/// The parameters whose array nothing changes, whatever the callers pass: no store, push or
/// shrink through the parameter or any name it is passed on under, and no hand-over to code the
/// analysis does not follow.
pub fn read_only_parameters(program: &Program) -> HashSet<BindingId> {
    let functions: HashSet<FunctionId> = program.functions.keys().copied().collect();
    let escape = Escape::analyze_parameters(
        program,
        &escape::Config {
            reachable: &functions,
            shapes: &crate::handover::tracked_shapes(program),
            // Why every function: each parameter gets a site of its own to follow.
            external: &functions,
            unknown_inputs: None,
            handed: &HashSet::default(),
            aliasing: true,
            array_members: escape::ArrayMembers::Private,
            private_statics: true,
        },
    );
    let graph = crate::call_graph::analyze(program);
    escape.unchanged_parameters(
        program.functions.values().flat_map(|function| {
            function
                .parameters
                .iter()
                .filter(|parameter| escape::has_origin(&parameter.ty))
                .map(move |parameter| (function.id, function.is_async, parameter.binding))
        }),
        &graph,
    )
}
