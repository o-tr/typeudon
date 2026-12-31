//! Holds a local `Uint16Array` in an Int32 backing when nothing but its indexing and its length
//! reaches it.
//!
//! ```ts
//! const count = new Uint16Array(16);
//! count[len] = (count[len] ?? 0) - 1; // wraps to 65535, by a mask
//! ```
//!
//! The kind says the elements are exact integers in 0..=65535 and that a store wraps, so every
//! read and write is the same as for a `Uint16Array`; only the extern that moves the element
//! changes, and with it the conversion to an Int32 that every arithmetic consumer paid.
//!
//! Why only a local that is indexed and measured: a call, a field, a `set`, a `subarray`, an
//! iteration or a closure parameter would have to agree on the backing, and an array that crosses
//! into one is not a candidate. Why after the range solve: ranges are keyed by expression, which
//! the rewrite keeps, and a solve over the retyped program would see an unfamiliar kind.
use crate::hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};
use typeudon_hir::HashSet;

fn narrow() -> ValueType {
    ValueType::typed_array(TypedArrayKind::Uint16)
}

fn wide() -> ValueType {
    ValueType::typed_array(TypedArrayKind::Uint16Wide)
}

/// The locals declared as a narrow `Uint16Array`.
#[derive(Default)]
struct Candidates(HashSet<BindingId>);

impl Visit for Candidates {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations) = &stmt.kind {
            for declaration in declarations {
                if declaration.binding.declared == narrow()
                    && matches!(
                        declaration.initializer.kind,
                        ExprKind::New {
                            target: NewTarget::TypedArray(TypedArrayKind::Uint16),
                            ..
                        }
                    )
                {
                    self.0.insert(declaration.binding.id);
                }
            }
        }
        visit::walk_stmt(self, stmt);
    }
}

/// Whether nothing but an index, an element store or `length` mentions the local, and nothing
/// writes it after its declaration.
fn only_indexed(index: &flow::Index<'_>, binding: BindingId) -> bool {
    !index.written_after_declaration(binding)
        && index.mentions(binding).reads.iter().all(|read| {
            matches!(
                read.role,
                flow::Role::Indexed { .. } | flow::Role::IndexedStore { .. } | flow::Role::Length
            )
        })
}

struct Retype<'a> {
    wide: &'a HashSet<BindingId>,
}

impl Retype<'_> {
    fn binding(&self, binding: &mut Binding) {
        if self.wide.contains(&binding.id) {
            binding.declared = wide();
        }
    }
    fn block(&mut self, block: &mut Block) {
        block.bindings.iter_mut().for_each(|b| self.binding(b));
    }
}

impl VisitMut for Retype<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => std::iter::once(body)
                .chain(catch)
                .chain(finalizer)
                .for_each(|block| self.block(block)),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    if self.wide.contains(&declaration.binding.id)
                        && let ExprKind::New {
                            target: NewTarget::TypedArray(kind),
                            ..
                        } = &mut declaration.initializer.kind
                    {
                        *kind = TypedArrayKind::Uint16Wide;
                    }
                    self.binding(&mut declaration.binding);
                }
            }
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &mut expr.kind
        {
            for handler in [fulfilled, rejected].into_iter().flatten() {
                if let PromiseHandlerBody::Block(block) = &mut handler.body {
                    self.block(block);
                }
            }
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// The program with every qualifying local retyped, or `None` when no local qualifies.
pub fn retyped(program: &Program) -> Option<Program> {
    let mut candidates = Candidates::default();
    visit::program(&mut candidates, program);
    let index = flow::Index::build(program);
    let wide: HashSet<BindingId> = candidates
        .0
        .into_iter()
        .filter(|id| only_indexed(&index, *id))
        .collect();
    if wide.is_empty() {
        return None;
    }
    let mut program = program.clone();
    let mut retype = Retype { wide: &wide };
    for function in program.functions.values_mut() {
        retype.block(&mut function.body);
    }
    visit_mut::program(&mut retype, &mut program);
    Some(program)
}
