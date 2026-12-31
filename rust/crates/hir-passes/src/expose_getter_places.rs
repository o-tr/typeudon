//! A getter that only returns a field of `this` is read as that field where a class test or the
//! projection after one asks which classes the value holds. The flow analysis follows a field
//! path from the test to the read and cannot follow a call, and the call does nothing else.
use super::split_entries::Next;
use typeudon_hir::HashMap;
use typeudon_hir::actions::reads_storage;
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

/// The returned expression of a function whose body is one `return` of a place under `this`.
fn returned_place(function: &Function) -> Option<&Expr> {
    if function.is_async || !function.parameters.is_empty() || function.object_fields.is_some() {
        return None;
    }
    let [statement] = function.body.statements.as_slice() else {
        return None;
    };
    let StmtKind::Return(Some(value)) = &statement.kind else {
        return None;
    };
    under_this(value).then_some(value)
}

/// A chain of fields and literal indexes from `this` or from a field of the behaviour.
fn under_this(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::This => true,
        // Without a receiver the field is one of `this`.
        ExprKind::Get {
            target: FieldTarget::Behavior(_) | FieldTarget::Object { .. },
            receiver: None,
        } => true,
        ExprKind::Get {
            target: FieldTarget::Object { .. },
            receiver: Some(receiver),
        } => under_this(receiver),
        ExprKind::ViewUpcast { value, .. } => under_this(value),
        ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
            matches!(index.kind, ExprKind::Literal(_)) && under_this(array)
        }
        _ => false,
    }
}

struct Expose {
    places: HashMap<FunctionId, Expr>,
    next: Next,
}

impl Expose {
    fn copy(&mut self, place: &Expr, receiver: Option<&Expr>, origin: Origin) -> Option<Expr> {
        let kind = match &place.kind {
            ExprKind::This => return receiver.cloned(),
            ExprKind::Get {
                target,
                receiver: inner,
            } => ExprKind::Get {
                target: *target,
                receiver: match inner {
                    Some(inner) => Some(Box::new(self.copy(inner, receiver, origin)?)),
                    // A read through `this` of the caller is written without a receiver too.
                    None => receiver
                        .filter(|receiver| !matches!(receiver.kind, ExprKind::This))
                        .cloned()
                        .map(Box::new),
                },
            },
            ExprKind::ViewUpcast {
                value,
                view,
                narrowing,
            } => ExprKind::ViewUpcast {
                value: Box::new(self.copy(value, receiver, origin)?),
                view: *view,
                narrowing: *narrowing,
            },
            ExprKind::Index(read) => read.rewrite(
                self.copy(&read.array, receiver, origin)?,
                self.copy(&read.index, receiver, origin)?,
            ),
            ExprKind::Literal(literal) => ExprKind::Literal(literal.clone()),
            _ => return None,
        };
        let id = self.next.expression().ok()?;
        Some(Expr { id, origin, kind })
    }

    fn expose(&mut self, value: &mut Expr) {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver,
            arguments,
        } = &value.kind
        else {
            return;
        };
        if !arguments.is_empty() || receiver.as_deref().is_some_and(|r| !reads_storage(r)) {
            return;
        }
        let Some(place) = self.places.get(function).cloned() else {
            return;
        };
        if let Some(read) = self.copy(&place, receiver.as_deref(), value.origin) {
            *value = read;
        }
    }
}

impl VisitMut for Expose {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::ViewIs { value, .. } | ExprKind::ViewDowncast { value, .. } =
            &mut expr.kind
        {
            self.expose(value);
        }
        visit_mut::walk_expr(self, expr);
    }
}

pub fn expose(program: &mut Program) {
    let places: HashMap<_, _> = program
        .functions
        .iter()
        .filter_map(|(id, function)| Some((*id, returned_place(function)?.clone())))
        .collect();
    if places.is_empty() {
        return;
    }
    let next = Next::after(program);
    visit_mut::program(&mut Expose { places, next }, program);
}
