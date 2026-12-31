use super::*;
use crate::hir::visit::{self, Visit};

pub(super) fn handler(
    body: &h::PromiseHandlerBody,
    outer: &HashSet<h::BindingId>,
) -> (Vec<h::BindingId>, Vec<h::CatchId>, bool) {
    struct Captures<'a> {
        outer: &'a HashSet<h::BindingId>,
        used: HashSet<h::BindingId>,
        caught_used: HashSet<h::CatchId>,
        caught_defined: HashSet<h::CatchId>,
        this: bool,
    }
    impl Captures<'_> {
        fn binding(&mut self, id: h::BindingId) {
            if self.outer.contains(&id) {
                self.used.insert(id);
            }
        }
        fn field(&mut self, target: h::FieldTarget, receiver: &Option<Box<h::Expr>>) {
            if receiver.is_some() {
                return;
            }
            self.this |= match target {
                h::FieldTarget::Behavior(_) | h::FieldTarget::Object { .. } => true,
                h::FieldTarget::Native(member) => member.is_behaviour_owner(),
                _ => false,
            };
        }
    }
    impl Visit for Captures<'_> {
        fn expr(&mut self, expr: &h::Expr) {
            // Reuse nested summaries so a chain does not repeatedly scan every inner body.
            if let h::ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } = &expr.kind
            {
                self.expr(promise);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    for binding in &handler.captures {
                        self.binding(*binding);
                    }
                    self.caught_used
                        .extend(handler.captures_caught.iter().copied());
                    self.this |= handler.captures_this;
                }
                return;
            }
            match &expr.kind {
                h::ExprKind::Local(id) => self.binding(*id),
                h::ExprKind::This => self.this = true,
                h::ExprKind::Caught(id)
                | h::ExprKind::CaughtIsError(id)
                | h::ExprKind::SetCaughtScalar { binding: id, .. } => {
                    self.caught_used.insert(*id);
                }
                h::ExprKind::Get { target, receiver } => self.field(*target, receiver),
                h::ExprKind::Call {
                    target:
                        h::CallTarget::Host(h::HostCall::Native(h::NativeMember::External(member))),
                    receiver: None,
                    ..
                } if member.access == h::ExternalAccess::Owner => self.this = true,
                h::ExprKind::Call {
                    target: h::CallTarget::Project { kind, .. },
                    receiver,
                    ..
                } if receiver.is_none()
                    && matches!(
                        kind,
                        h::CallableKind::InstanceMethod | h::CallableKind::ObjectMethod
                    ) =>
                {
                    self.this = true
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
        fn stmt(&mut self, stmt: &h::Stmt) {
            if let h::StmtKind::Try {
                catch_binding: Some(id),
                ..
            } = &stmt.kind
            {
                self.caught_defined.insert(*id);
            }
            visit::walk_stmt(self, stmt);
        }
        fn place(&mut self, place: &h::Place) {
            match place {
                h::Place::Local(id) => self.binding(*id),
                h::Place::Field { target, receiver } => self.field(*target, receiver),
                _ => {}
            }
            visit::walk_place(self, place);
        }
    }
    let mut scan = Captures {
        outer,
        used: HashSet::default(),
        caught_used: HashSet::default(),
        caught_defined: HashSet::default(),
        this: false,
    };
    match body {
        h::PromiseHandlerBody::Expression(value) => scan.expr(value),
        h::PromiseHandlerBody::Block(block) => {
            for statement in &block.statements {
                scan.stmt(statement);
            }
        }
    }
    let mut captures: Vec<_> = scan.used.into_iter().collect();
    captures.sort_unstable();
    let mut caught: Vec<_> = scan
        .caught_used
        .difference(&scan.caught_defined)
        .copied()
        .collect();
    caught.sort_unstable();
    (captures, caught, scan.this)
}
