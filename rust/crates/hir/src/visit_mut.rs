//! The mutating counterpart of `visit`: the same exhaustive, order-preserving traversal, including
//! the bodies of Promise handlers, which are reachable only through an expression.
use super::*;

pub trait VisitMut {
    fn expr(&mut self, expr: &mut Expr) {
        walk_expr(self, expr);
    }
    fn statements(&mut self, statements: &mut Vec<Stmt>) {
        walk_statements(self, statements);
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &mut Place) {
        walk_place(self, place);
    }
    fn function(&mut self, function: &mut Function) {
        walk_function(self, function);
    }
}
pub fn program(visitor: &mut impl VisitMut, program: &mut Program) {
    for declaration in &mut program.modules {
        visitor.expr(&mut declaration.initializer);
    }
    for field in &mut program.fields {
        if let FieldInitializer::Runtime(value) = &mut field.initializer {
            visitor.expr(value);
        }
    }
    for field in &mut program.objects.persistent {
        if let Some(value) = &mut field.initializer {
            visitor.expr(value);
        }
    }
    for function in program.functions.values_mut() {
        visitor.function(function);
    }
}
pub fn walk_function<V: VisitMut + ?Sized>(visitor: &mut V, function: &mut Function) {
    if let Some(fields) = &mut function.object_fields {
        for field in fields {
            if let Some(value) = &mut field.initializer {
                visitor.expr(value);
            }
        }
    }
    for parameter in &mut function.parameters {
        if let ParameterInit::Default(value) = &mut parameter.initialization {
            visitor.expr(value);
        }
    }
    visitor.statements(&mut function.body.statements);
}
pub fn walk_statements<V: VisitMut + ?Sized>(visitor: &mut V, statements: &mut [Stmt]) {
    for statement in statements {
        visitor.stmt(statement);
    }
}
pub fn walk_stmt<V: VisitMut + ?Sized>(visitor: &mut V, stmt: &mut Stmt) {
    match &mut stmt.kind {
        StmtKind::Block(block) => {
            visitor.statements(&mut block.statements);
        }
        StmtKind::Declare(ds) => {
            for d in ds {
                visitor.expr(&mut d.initializer);
            }
        }
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => {
            for block in std::iter::once(body).chain(catch).chain(finalizer) {
                visitor.statements(&mut block.statements);
            }
        }
        StmtKind::Throw(value) | StmtKind::Eval(value) => visitor.expr(value),
        StmtKind::Return(value) => {
            if let Some(value) = value {
                visitor.expr(value);
            }
        }
        StmtKind::If { test, yes, no } => {
            visitor.expr(test);
            visitor.stmt(yes);
            if let Some(no) = no {
                visitor.stmt(no);
            }
        }
        StmtKind::While { test, body } => {
            visitor.expr(test);
            visitor.stmt(body);
        }
        StmtKind::DoWhile { body, test } => {
            visitor.stmt(body);
            visitor.expr(test);
        }
        StmtKind::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(init) = init {
                match init {
                    ForInit::Declarations(ds) => {
                        for d in ds {
                            visitor.expr(&mut d.initializer);
                        }
                    }
                    ForInit::Expression(value) => visitor.expr(value),
                }
            }
            if let Some(test) = test {
                visitor.expr(test);
            }
            visitor.stmt(body);
            if let Some(update) = update {
                visitor.expr(update);
            }
        }
        StmtKind::ForOf { iterable, body, .. } => {
            visitor.expr(iterable);
            visitor.stmt(body);
        }
        StmtKind::Switch {
            discriminant,
            cases,
        } => {
            visitor.expr(discriminant);
            for case in cases {
                if let Some(test) = &mut case.test {
                    visitor.expr(test);
                }
                visitor.statements(&mut case.body);
            }
        }
        StmtKind::Empty | StmtKind::Break | StmtKind::Continue => {}
    }
}
pub fn walk_place<V: VisitMut + ?Sized>(visitor: &mut V, place: &mut Place) {
    match place {
        Place::Field { receiver, .. } => {
            if let Some(receiver) = receiver {
                visitor.expr(receiver);
            }
        }
        Place::Index { array, index } => {
            visitor.expr(array);
            visitor.expr(index);
        }
        Place::Local(_) | Place::Module(_) => {}
    }
}
pub fn walk_expr<V: VisitMut + ?Sized>(visitor: &mut V, expr: &mut Expr) {
    match &mut expr.kind {
        ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_) => {}
        ExprKind::Await(argument) | ExprKind::Unary { argument, .. } => visitor.expr(argument),
        ExprKind::SetCaughtScalar { value, .. }
        | ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::MixedNarrow { value, .. }
        | ExprKind::NumberText { value, .. }
        | ExprKind::ViewIs { value, .. } => visitor.expr(value),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            visitor.expr(left);
            visitor.expr(right);
        }
        ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } => {
            visitor.expr(promise);
            for handler in [fulfilled, rejected].into_iter().flatten() {
                match &mut handler.body {
                    PromiseHandlerBody::Expression(value) => visitor.expr(value),
                    PromiseHandlerBody::Block(block) => {
                        visitor.statements(&mut block.statements);
                    }
                }
            }
        }
        ExprKind::Conditional { test, yes, no } => {
            visitor.expr(test);
            visitor.expr(yes);
            visitor.expr(no);
        }
        ExprKind::Assign { target, value, .. } => {
            visitor.place(target);
            visitor.expr(value);
        }
        ExprKind::Update { target, .. } => visitor.place(target),
        ExprKind::Call {
            receiver,
            arguments,
            ..
        } => {
            if let Some(receiver) = receiver {
                visitor.expr(receiver);
            }
            for argument in arguments {
                visitor.expr(argument);
            }
        }
        ExprKind::New { arguments, .. } => {
            for argument in arguments {
                visitor.expr(argument);
            }
        }
        ExprKind::Get { receiver, .. } => {
            if let Some(receiver) = receiver {
                visitor.expr(receiver);
            }
        }
        ExprKind::Index(crate::IndexRead { array, index, .. }) => {
            visitor.expr(array);
            visitor.expr(index);
        }
        ExprKind::Record { fields, .. } => {
            for field in fields {
                visitor.expr(field.value_mut());
            }
        }
        ExprKind::Array { items, .. } => {
            for item in items {
                match item {
                    ArrayItem::Element(value) | ArrayItem::Spread(value) => visitor.expr(value),
                    ArrayItem::Guarded { test, value, .. } => {
                        visitor.expr(test);
                        visitor.expr(value);
                    }
                }
            }
        }
        ExprKind::Template { expressions, .. } => {
            for value in expressions {
                visitor.expr(value);
            }
        }
    }
}
