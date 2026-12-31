//! `x op= v` on a plain bigint local, module variable or object field becomes `x = x op v`, so
//! that each analysis and each lowering meets one spelling of the arithmetic.
//!
//! Why only a receiver that reads fields and names: it is evaluated a second time for the old
//! value. Why only bigint: a `+=` on text or on a Number has lowerings of its own.
use super::split_entries::{Next, carry_facts};
use anyhow::Result;
use typeudon_hir::actions::copy_storage;
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::{HashMap, *};

struct Expand<'a> {
    bindings: HashMap<BindingId, ValueType>,
    shapes: &'a HashMap<ShapeId, Vec<ReadyField>>,
    next: Next,
    /// Each expression copied, with the copy.
    copied: Vec<(ExprId, ExprId)>,
    failed: Option<anyhow::Error>,
}

impl Expand<'_> {
    /// The expression that reads `place`, when it holds a plain bigint.
    fn read(&mut self, place: &Place) -> Option<Result<Expr>> {
        let bigint = ValueType::plain(ScalarKind::BigInt);
        let kind = match place {
            Place::Local(id) => {
                (self.bindings.get(id) == Some(&bigint)).then_some(ExprKind::Local(*id))
            }
            Place::Module(id) => {
                (self.bindings.get(id) == Some(&bigint)).then_some(ExprKind::Module(*id))
            }
            Place::Field {
                target: target @ FieldTarget::Object { shape, field },
                receiver,
            } => {
                let plain = self
                    .shapes
                    .get(shape)
                    .and_then(|fields| fields.iter().find(|entry| entry.identity() == *field))
                    .is_some_and(|entry| entry.writable_value().is_ok_and(|(ty, _)| ty == bigint));
                if !plain {
                    return None;
                }
                let receiver = match receiver.as_deref() {
                    Some(receiver) => {
                        let next = &mut self.next;
                        let (copy, renamed) =
                            copy_storage(receiver, &mut || next.expression_id().ok())?;
                        self.copied.extend(renamed);
                        Some(Box::new(copy))
                    }
                    None => None,
                };
                Some(ExprKind::Get {
                    target: *target,
                    receiver,
                })
            }
            _ => None,
        }?;
        Some(self.next.expr(kind))
    }
}

/// The declared type of every binding.
#[derive(Default)]
struct Bindings(HashMap<BindingId, ValueType>);

impl Bindings {
    fn declare(&mut self, binding: &Binding) {
        self.0.insert(binding.id, binding.declared);
    }
}

impl Visit for Bindings {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => block.bindings.iter().for_each(|b| self.declare(b)),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations.iter().for_each(|d| self.declare(&d.binding)),
            StmtKind::ForOf { binding, .. } => self.declare(binding),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

pub fn expand(program: &mut Program) -> Result<()> {
    let mut bindings = Bindings::default();
    visit::program(&mut bindings, program);
    for declaration in &program.modules {
        bindings.declare(&declaration.binding);
    }
    for function in program.functions.values() {
        for parameter in &function.parameters {
            bindings.0.insert(parameter.binding, parameter.ty);
        }
        for binding in function
            .default_locals
            .iter()
            .chain(&function.body.bindings)
        {
            bindings.declare(binding);
        }
    }
    let next = Next::after(program);
    let mut expand = Expand {
        bindings: bindings.0,
        shapes: &program.objects.shapes,
        next,
        copied: Vec::new(),
        failed: None,
    };
    for declaration in &mut program.modules {
        expand.expr(&mut declaration.initializer);
    }
    for function in program.functions.values_mut() {
        for statement in &mut function.body.statements {
            expand.stmt(statement);
        }
    }
    if let Some(error) = expand.failed {
        return Err(error);
    }
    let copied = expand.copied;
    for (old, new) in copied {
        carry_facts(program, old, new);
    }
    Ok(())
}

impl VisitMut for Expand<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        let ExprKind::Assign {
            operator,
            target,
            value,
        } = &mut expr.kind
        else {
            return;
        };
        let Some(binary) = operator.to_binary_operator() else {
            return;
        };
        let Some(old) = self.read(target) else {
            return;
        };
        let combined = old.and_then(|mut old| {
            old.origin = expr.origin;
            let operand = std::mem::replace(value, Box::new(old.clone()));
            let mut combined = self.next.expr(ExprKind::Binary {
                operator: binary,
                left: Box::new(old),
                right: operand,
            })?;
            combined.origin = expr.origin;
            Ok(combined)
        });
        match combined {
            Ok(combined) => {
                **value = combined;
                *operator = AssignmentOperator::Assign;
            }
            Err(error) => {
                self.failed.get_or_insert(error);
            }
        }
    }
}
