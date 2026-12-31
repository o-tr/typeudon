//! A call of a method that only returns a field of its receiver is that field's read.
//!
//! `get items() { return this.values; }` called as `box.items` is `box.values` to every analysis
//! that names a value by the object and the field it is stored in: length relations, element facts
//! and presence proofs of an array, and the range and aliasing facts of any field. A call is the
//! name of no field, so each of them lost what it knew at the call.
//!
//! Only a call of the method that the class itself declares is rewritten (the call names the shape
//! of the field's owner), of a method that is not async, takes no parameter and whose body is the
//! one `return`. The method stays: it may be called through an interface or from outside.
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, *};

struct Accessors {
    fields: HashMap<FunctionId, (ShapeId, FieldId)>,
    constructing: bool,
}

impl VisitMut for Accessors {
    fn function(&mut self, function: &mut Function) {
        self.constructing = function.kind == CallableKind::Constructor;
        visit_mut::walk_function(self, function);
        self.constructing = false;
    }

    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        let ExprKind::Call {
            target:
                CallTarget::Project {
                    function,
                    kind: CallableKind::ObjectMethod | CallableKind::InstanceMethod,
                    shape: Some(shape),
                },
            receiver,
            arguments,
        } = &mut expr.kind
        else {
            return;
        };
        if !arguments.is_empty() {
            return;
        }
        // Why not during construction: the instance is not published yet, so a read through
        // `this` written out is refused where the call is admitted after initialization.
        if self.constructing
            && receiver
                .as_deref()
                .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
        {
            return;
        }
        let Some(&(owner, field)) = self.fields.get(function) else {
            return;
        };
        if owner != *shape {
            return;
        }
        let receiver = receiver.take();
        expr.kind = ExprKind::Get {
            target: FieldTarget::Object {
                shape: owner,
                field,
            },
            receiver,
        };
    }
}

/// The exact field an ordinary method reads without other effects, so that its call can be
/// inlined.
pub fn transparent_receiver_field(function: &Function) -> Option<(ShapeId, FieldId)> {
    if function.is_async
        || !matches!(
            function.kind,
            CallableKind::ObjectMethod | CallableKind::InstanceMethod
        )
        || !function.parameters.is_empty()
        || !function.default_locals.is_empty()
    {
        return None;
    }
    let [
        Stmt {
            kind: StmtKind::Return(Some(value)),
            ..
        },
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    match &value.kind {
        ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            receiver,
        } if receiver
            .as_deref()
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
            && function.object_shape == Some(*shape) =>
        {
            Some((*shape, *field))
        }
        _ => None,
    }
}

pub fn inline(program: &mut Program) {
    let accessors: HashMap<FunctionId, (ShapeId, FieldId)> = program
        .functions
        .values()
        .filter_map(|function| {
            transparent_receiver_field(function).map(|field| (function.id, field))
        })
        .collect();
    if !accessors.is_empty() {
        let mut rewrite = Accessors {
            fields: accessors,
            constructing: false,
        };
        visit_mut::program(&mut rewrite, program);
    }
}
